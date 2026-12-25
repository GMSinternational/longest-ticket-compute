/-
# 最長片道切符：検査器の正しさの証明（有効な経路が行を満たすこと、弱双対性）

有効な経路 `r` から変数の値 `vec N r`（枝の使用 x、駅の使用 p、端点の q と d）を作り、
次のことを示す。

* `vec_bounds`：どの値も 0 以上 1 以下である。
* `cost_vec`：目的関数の値は、経路の長さに等しい。
* `rows_sat`：線形緩和の行 `rows` を、すべて満たす。
* `weak_duality`、`weak_duality_bits`：行をすべて満たす値について、双対の係数から目的関数の上界が決まる。
* `leaf_bound`：有効な経路の長さは、分枝限定法の木の葉で双対の係数から決まる上界以下である。

経路の形は、一本の線、輪、輪と線のつながったものの3種類がある。始発駅を `s`、最後の駅を `t` とすると、
`q` と `d` は次のように決める。

* `t` を途中で通っていない（一本の線）：`q` は `s` と `t` で 1、`d` はすべて 0。
* `t = s`（輪）：`q` も `d` もすべて 0。
* `t` は途中で通った駅で、`s` と異なる（輪と線）：`q` は `s` で 1、`d` は `t` で 1。
-/
import LeanFormal.Railway.LongestTicket.Check
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LongestTicket

/-! ### 行の値 -/

/-- 係数の並び `l` の、値 `z` での値 `Σ a * z j`。 -/
def ev (z : Nat → Int) (l : List (Nat × Int)) : Int := (l.map fun p => p.2 * z p.1).sum

/-- 値 `z` が行を満たす。 -/
def Sat (z : Nat → Int) (r : Row) : Prop := ev z r.1 ≤ r.2

/-- 成り立てば 1、成り立たなければ 0。 -/
def ind (P : Prop) [Decidable P] : Int := if P then 1 else 0

theorem ind_nonneg (P : Prop) [Decidable P] : 0 ≤ ind P := by unfold ind; split <;> simp
theorem ind_le_one (P : Prop) [Decidable P] : ind P ≤ 1 := by unfold ind; split <;> simp
theorem ind_pos {P : Prop} [Decidable P] (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_neg {P : Prop} [Decidable P] (h : ¬P) : ind P = 0 := by simp [ind, h]

theorem ev_nil (z : Nat → Int) : ev z [] = 0 := rfl

theorem ev_cons (z : Nat → Int) (p : Nat × Int) (l : List (Nat × Int)) :
    ev z (p :: l) = p.2 * z p.1 + ev z l := by simp [ev]

theorem ev_append (z : Nat → Int) (l m : List (Nat × Int)) :
    ev z (l ++ m) = ev z l + ev z m := by simp [ev]

theorem ev_const (z : Nat → Int) (f : Nat → Nat) (a : Int) (l : List Nat) :
    ev z (l.map fun i => (f i, a)) = a * (l.map fun i => z (f i)).sum := by
  induction l with
  | nil => simp [ev]
  | cons i l ih => simp only [List.map_cons, ev_cons, ih, List.sum_cons]; ring

theorem ev_neg (z : Nat → Int) (l : List (Nat × Int)) :
    ev z (l.map fun p => (p.1, -p.2)) = -ev z l := by
  induction l with
  | nil => simp [ev]
  | cons p l ih => simp only [List.map_cons, ev_cons, ih]; ring

/-! ### 並びの和についての補題 -/

theorem sum_nonneg' (f : Nat → Int) (l : List Nat) (h : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    simp only [List.map_cons, List.sum_cons]; omega

theorem le_sum_of_mem (f : Nat → Int) (l : List Nat) (h : ∀ i ∈ l, 0 ≤ f i) {a : Nat}
    (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have h1 := h b (by simp)
    have h2 := sum_nonneg' f l fun i hi => h i (by simp [hi])
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := ih (fun i hi => h i (by simp [hi])) ha; omega

theorem sum_le_length (f : Nat → Int) (l : List Nat) (h : ∀ i ∈ l, f i ≤ 1) :
    (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1 := h b (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; omega

/-- 1 以下の値の並びに 0 があれば、和は長さより小さい。 -/
theorem sum_lt_length (f : Nat → Int) (l : List Nat) (h : ∀ i ∈ l, f i ≤ 1) {a : Nat}
    (ha : a ∈ l) (h0 : f a = 0) : (l.map f).sum ≤ (l.length : Int) - 1 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have h1 := h b (by simp)
    have hl : ∀ i ∈ l, f i ≤ 1 := fun i hi => h i (by simp [hi])
    have h2 := sum_le_length f l hl
    simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := ih hl ha; omega

theorem sum_ind_eq_filter (P : Nat → Prop) [DecidablePred P] (l : List Nat) :
    (l.map fun i => ind (P i)).sum = ((l.filter fun i => decide (P i)).length : Int) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : P a
    · simp [h, ind]; omega
    · simp [h, ind]

theorem sum_ind_mul (P : Nat → Prop) [DecidablePred P] (f : Nat → Int) (l : List Nat) :
    (l.map fun i => f i * ind (P i)).sum = ((l.filter fun i => decide (P i)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : P a <;> simp [h, ind]

/-- 重複のない2つの並びで、共通部分の和はどちらの側から数えても同じ。 -/
theorem sum_inter (A E : List Nat) (hA : A.Nodup) (hE : E.Nodup) (f : Nat → Int) :
    (A.map fun i => f i * ind (i ∈ E)).sum = (E.map fun i => f i * ind (i ∈ A)).sum := by
  rw [sum_ind_mul (· ∈ E) f A, sum_ind_mul (· ∈ A) f E]
  apply List.Perm.sum_eq
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup (hA.filter _) (hE.filter _)]
  intro a
  simp [and_comm]

/-- `0, …, n-1` のうち `a` に等しいものは高々1つ。 -/
theorem sum_range_eq_le (n a : Nat) : ((List.range n).map fun v => ind (v = a)).sum ≤ 1 := by
  have h := sum_inter (List.range n) [a] List.nodup_range (by simp) (fun _ => 1)
  simp only [List.mem_singleton, one_mul, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at h
  rw [h]; exact ind_le_one _

/-! ### 経路を帰納的に扱う -/

/-- 駅の列と枝の列が、路線網の上のつながった道になっている。 -/
inductive Walk (N : Net) : List Nat → List Nat → Prop
  | nil (a : Nat) : Walk N [a] []
  | cons {a b e : Nat} {vs es : List Nat} (h : Joins (N.edge e) a b)
      (hw : Walk N (b :: vs) es) : Walk N (a :: b :: vs) (e :: es)

theorem walk_of (N : Net) (es : List Nat) : ∀ vs : List Nat, vs.length = es.length + 1 →
    (∀ i < es.length, Joins (N.edge (es.getD i 0)) (vs.getD i 0) (vs.getD (i + 1) 0)) →
    Walk N vs es := by
  induction es with
  | nil =>
    intro vs hl _
    match vs, hl with
    | [a], _ => exact .nil a
  | cons e es ih =>
    intro vs hl hj
    match vs, hl with
    | a :: b :: vs, hl =>
      refine .cons (by simpa using hj 0 (by simp)) (ih _ (by simpa using hl) ?_)
      intro i hi
      simpa using hj (i + 1) (by simpa using hi)

theorem Valid.walk {N : Net} {r : Route} (h : Valid N r) : Walk N r.verts r.edges :=
  walk_of N r.edges r.verts h.length_verts h.joins

/-- 枝 `i` が駅 `v` に接する。 -/
def Inc (N : Net) (i v : Nat) : Prop := (N.edge i).u = v ∨ (N.edge i).v = v

instance (N : Net) (i v : Nat) : Decidable (Inc N i v) := by unfold Inc; infer_instance

theorem ind_inc {N : Net} {e a b : Nat} (hj : Joins (N.edge e) a b)
    (hne : (N.edge e).u ≠ (N.edge e).v) (v : Nat) :
    ind (Inc N e v) = ind (v = a) + ind (v = b) := by
  have hi : Inc N e v ↔ v = a ∨ v = b := by
    unfold Inc
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
  have hab : a ≠ b := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hne <;> omega
  by_cases ha : v = a
  · rw [ind_pos (hi.2 (.inl ha)), ind_pos ha, ind_neg (by omega)]; rfl
  · by_cases hb : v = b
    · rw [ind_pos (hi.2 (.inr hb)), ind_neg ha, ind_pos hb]; rfl
    · rw [ind_neg (by rw [hi]; omega), ind_neg ha, ind_neg hb]; rfl

/-- 次数の式：道の枝のうち `v` に接するものの数は、`v` を通る回数の2倍から、両端の分を引いたもの。 -/
theorem Walk.degree {N : Net} {vs es : List Nat} (hw : Walk N vs es)
    (hne : ∀ e ∈ es, (N.edge e).u ≠ (N.edge e).v) (v : Nat) :
    (es.map fun e => ind (Inc N e v)).sum =
      2 * (vs.count v : Int) - ind (v = vs.headD 0) - ind (v = vs.getLastD 0) := by
  induction hw with
  | nil a =>
    by_cases h : v = a
    · subst h; simp [ind]
    · simp [ind, h, Ne.symm h]
  | @cons a b e vs es h hw ih =>
    have ih := ih fun e he => hne e (by simp [he])
    have h1 := ind_inc h (hne e (by simp)) v
    have hc : ((a :: b :: vs).count v : Int) = ((b :: vs).count v : Int) + ind (v = a) := by
      rw [List.count_cons]
      by_cases h : v = a
      · subst h; simp [ind]
      · simp [ind, h, Ne.symm h]
    have hl : (a :: b :: vs).getLastD 0 = (b :: vs).getLastD 0 := by simp
    simp only [List.map_cons, List.sum_cons]
    have e1 : ind (v = (b :: vs).headD 0) = ind (v = b) := rfl
    have e2 : ind (v = (a :: b :: vs).headD 0) = ind (v = a) := rfl
    rw [ih, h1, hc, hl, e1, e2]
    ring

/-- 道の枝の両端は、どちらも道の駅である。 -/
theorem Walk.ends_mem {N : Net} {vs es : List Nat} (hw : Walk N vs es) :
    ∀ e ∈ es, (N.edge e).u ∈ vs ∧ (N.edge e).v ∈ vs := by
  induction hw with
  | nil a => simp
  | @cons a b e vs es h hw ih =>
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · exact ⟨List.mem_cons_of_mem _ (ih i hi).1, List.mem_cons_of_mem _ (ih i hi).2⟩

/-- 道のどの枝も `f` の値の違う駅を結ばなければ、道の駅の `f` の値はすべて等しい。 -/
theorem Walk.const {N : Net} {vs es : List Nat} (hw : Walk N vs es) (f : Nat → Bool)
    (h : ∀ e ∈ es, f (N.edge e).u = f (N.edge e).v) : ∀ v ∈ vs, f v = f (vs.headD 0) := by
  induction hw with
  | nil a => simp
  | @cons a b e vs es hj hw ih =>
    have ih := ih fun e he => h e (by simp [he])
    have he := h e (by simp)
    have hab : f b = f a := by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at he <;> simp [he]
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · rfl
    · have := ih v hv
      simp only [List.headD_cons] at this ⊢
      rw [this, hab]

/-! ### 経路から作る値 -/

/-- 始発駅。 -/
def Route.src (r : Route) : Nat := r.verts.headD 0

/-- 最後の駅。 -/
def Route.dst (r : Route) : Nat := r.verts.getLastD 0

/-- 最後の駅を、途中ですでに通っている。 -/
def Route.Closed (r : Route) : Prop := r.dst ∈ r.verts.dropLast

instance (r : Route) : Decidable r.Closed := by unfold Route.Closed; infer_instance

/-- 端点の変数 `q`。 -/
def Route.q (r : Route) (v : Nat) : Int :=
  if r.Closed then (if r.dst = r.src then 0 else ind (v = r.src))
  else ind (v = r.src) + ind (v = r.dst)

/-- 端点の変数 `d`。 -/
def Route.d (r : Route) (v : Nat) : Int :=
  if r.Closed ∧ r.dst ≠ r.src then ind (v = r.dst) else 0

/-- 経路から作る変数の値。番号の付け方は `Check.lean` と同じ。 -/
def vec (N : Net) (r : Route) (j : Nat) : Int :=
  if j < N.nE then ind (j ∈ r.edges)
  else if j < N.nE + N.nV then ind (j - N.nE ∈ r.verts)
  else if j < N.nE + 2 * N.nV then r.q (j - (N.nE + N.nV))
  else r.d (j - (N.nE + 2 * N.nV))

section Vec
variable {N : Net} {r : Route}

theorem vec_x {i : Nat} (h : i < N.nE) : vec N r i = ind (i ∈ r.edges) := by simp [vec, h]

theorem vec_p {v : Nat} (h : v < N.nV) : vec N r (N.ip v) = ind (v ∈ r.verts) := by
  unfold vec Net.ip
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

theorem vec_q {v : Nat} (h : v < N.nV) : vec N r (N.iq v) = r.q v := by
  unfold vec Net.iq
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; omega

theorem vec_d (v : Nat) : vec N r (N.id v) = r.d v := by
  unfold vec Net.id
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

end Vec

section Sound
variable {N : Net} {r : Route}

theorem Valid.split (h : Valid N r) : r.verts = r.verts.dropLast ++ [r.dst] := by
  have hne : r.verts ≠ [] := by
    intro h0; have := h.length_verts; rw [h0] at this; simp at this
  have h1 := List.dropLast_append_getLast hne
  have h2 : r.dst = r.verts.getLast hne := by
    unfold Route.dst
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
  rw [h2]; exact h1.symm

theorem Valid.src_mem (h : Valid N r) : r.src ∈ r.verts.dropLast := by
  have h1 := h.length_verts
  unfold Route.src
  match hv : r.verts with
  | [] => rw [hv] at h1; simp at h1
  | [a] => rw [hv] at h1; exact absurd (by simpa using h1) h.nonempty
  | a :: b :: l => simp

theorem Valid.dst_mem (h : Valid N r) : r.dst ∈ r.verts := by
  rw [h.split]; simp

/-- 駅 `v` を通る回数。最後の駅を途中でも通っていれば、その駅だけ2回になる。 -/
theorem Valid.count (h : Valid N r) (v : Nat) :
    (r.verts.count v : Int) = ind (v ∈ r.verts.dropLast) + ind (v = r.dst) := by
  conv_lhs => rw [h.split]
  rw [List.count_append]
  have h1 : (r.verts.dropLast.count v : Int) = ind (v ∈ r.verts.dropLast) := by
    by_cases hv : v ∈ r.verts.dropLast
    · rw [List.count_eq_one_of_mem h.verts_nodup hv, ind_pos hv]; rfl
    · rw [List.count_eq_zero_of_not_mem hv, ind_neg hv]; rfl
  have h2 : ([r.dst].count v : Int) = ind (v = r.dst) := by
    by_cases hv : v = r.dst
    · subst hv; simp [ind]
    · simp [ind, hv, Ne.symm hv]
  push_cast; rw [h1, h2]

theorem Valid.mem_verts (h : Valid N r) (v : Nat) :
    v ∈ r.verts ↔ v ∈ r.verts.dropLast ∨ v = r.dst := by
  conv_lhs => rw [h.split]
  simp

/-- 2 × 通る回数から両端の分を引いたものは、`2 p - q + d` に等しい（経路の3つの形すべてで）。 -/
theorem Valid.balance (h : Valid N r) (v : Nat) :
    2 * (r.verts.count v : Int) - ind (v = r.src) - ind (v = r.dst) =
      2 * ind (v ∈ r.verts) - r.q v + r.d v := by
  rw [h.count v]
  have hs := h.src_mem
  have hm := h.mem_verts v
  unfold Route.q Route.d
  by_cases hc : r.Closed
  · have hc' : r.dst ∈ r.verts.dropLast := hc
    by_cases hst : r.dst = r.src
    · rw [ite_eq_left hc, ite_eq_left hst, ite_eq_right (by simp [hst]), hst]
      by_cases hv : v = r.src
      · have h1 : v ∈ r.verts.dropLast := hv ▸ hs
        rw [ind_pos h1, ind_pos (hm.2 (.inl h1)), ind_pos hv]; ring
      · have : v ∈ r.verts ↔ v ∈ r.verts.dropLast := by rw [hm, hst]; simp [hv]
        simp only [this, ind_neg hv]; ring
    · rw [ite_eq_left hc, ite_eq_right hst, ite_eq_left ⟨hc, hst⟩]
      by_cases hv : v = r.dst
      · have h1 : v ∈ r.verts.dropLast := hv ▸ hc'
        rw [ind_pos h1, ind_pos (hm.2 (.inl h1)), ind_pos hv]; ring
      · have : v ∈ r.verts ↔ v ∈ r.verts.dropLast := by rw [hm]; simp [hv]
        simp only [this, ind_neg hv]; ring
  · have hc' : r.dst ∉ r.verts.dropLast := hc
    rw [ite_eq_right hc, ite_eq_right (by simp [hc])]
    by_cases hv : v = r.dst
    · have h1 : v ∉ r.verts.dropLast := hv ▸ hc'
      rw [ind_neg h1, ind_pos (hm.2 (.inr hv)), ind_pos hv]; ring
    · have : v ∈ r.verts ↔ v ∈ r.verts.dropLast := by rw [hm]; simp [hv]
      simp only [this, ind_neg hv]; ring

theorem Route.d_nonneg (r : Route) (v : Nat) : 0 ≤ r.d v := by
  unfold Route.d; split
  · exact ind_nonneg _
  · simp

theorem Route.q_nonneg (r : Route) (v : Nat) : 0 ≤ r.q v := by
  have h1 := ind_nonneg (v = r.src)
  have h2 := ind_nonneg (v = r.dst)
  unfold Route.q; split_ifs <;> omega

theorem Valid.q_le (h : Valid N r) (v : Nat) : r.q v ≤ ind (v ∈ r.verts) := by
  have hs : r.src ∈ r.verts := (h.mem_verts _).2 (.inl h.src_mem)
  have hsv : ind (v = r.src) ≤ ind (v ∈ r.verts) := by
    by_cases hv : v = r.src
    · rw [ind_pos hv, ind_pos (hv ▸ hs)]
    · rw [ind_neg hv]; exact ind_nonneg _
  unfold Route.q
  split_ifs with hc hst
  · exact ind_nonneg _
  · exact hsv
  · by_cases hv : v = r.dst
    · have hne : ¬v = r.src := by
        intro h1; exact hc (by unfold Route.Closed; rw [← hv, h1]; exact h.src_mem)
      rw [ind_neg hne, ind_pos hv, ind_pos (hv ▸ h.dst_mem)]; simp
    · rw [ind_neg hv]; simpa using hsv

theorem Valid.d_le (h : Valid N r) (v : Nat) : r.d v ≤ ind (v ∈ r.verts) := by
  unfold Route.d
  split_ifs
  · by_cases hv : v = r.dst
    · rw [ind_pos hv, ind_pos (hv ▸ h.dst_mem)]
    · rw [ind_neg hv]; exact ind_nonneg _
  · exact ind_nonneg _

/-! ### 値の範囲と目的関数 -/

/-- どの変数の値も 0 以上 1 以下である。 -/
theorem vec_bounds (h : Valid N r) (j : Nat) : 0 ≤ vec N r j ∧ vec N r j ≤ 1 := by
  unfold vec
  split_ifs
  · exact ⟨ind_nonneg _, ind_le_one _⟩
  · exact ⟨ind_nonneg _, ind_le_one _⟩
  · exact ⟨r.q_nonneg _, (h.q_le _).trans (ind_le_one _)⟩
  · exact ⟨r.d_nonneg _, (h.d_le _).trans (ind_le_one _)⟩

/-- 目的関数の値は、経路の長さに等しい。 -/
theorem cost_vec (h : Valid N r) :
    ((List.range N.nE).map fun j => N.cost j * vec N r j).sum = (r.length N : Int) := by
  have h1 : ((List.range N.nE).map fun j => N.cost j * vec N r j) =
      (List.range N.nE).map fun j => ((N.edge j).w : Int) * ind (j ∈ r.edges) := by
    apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.1 hj
    rw [vec_x hj]; simp [Net.cost, hj]
  rw [h1, sum_inter _ _ List.nodup_range h.edges_nodup (fun j => ((N.edge j).w : Int))]
  have h2 : (r.edges.map fun i => ((N.edge i).w : Int) * ind (i ∈ List.range N.nE)) =
      r.edges.map fun i => ((N.edge i).w : Int) := by
    apply List.map_congr_left
    intro i hi
    have hm : i ∈ List.range N.nE := List.mem_range.2 (h.edges_lt i hi)
    rw [ind_pos hm]; ring
  rw [h2]; unfold Route.length
  induction r.edges with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; rfl

/-! ### 各種の行 -/

theorem edge_mem {i : Nat} (h : i < N.nE) : N.edge i ∈ N.edges := by
  have h' : i < N.edges.length := h
  have he : N.edge i = N.edges[i] := by simp [Net.edge, List.getD_eq_getElem?_getD, h']
  rw [he]; exact List.getElem_mem h'

theorem incident_sum (h : Valid N r) (v : Nat) :
    ((N.incident v).map fun i => vec N r i).sum = (r.edges.map fun e => ind (Inc N e v)).sum := by
  have h1 : ((N.incident v).map fun i => vec N r i) =
      (N.incident v).map fun i => (1 : Int) * ind (i ∈ r.edges) := by
    apply List.map_congr_left
    intro i hi
    have hi : i < N.nE := List.mem_range.1 (List.mem_filter.1 hi).1
    rw [vec_x hi]; ring
  have hnd : (N.incident v).Nodup := List.nodup_range.filter _
  rw [h1, sum_inter _ _ hnd h.edges_nodup (fun _ => 1)]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i < N.nE := h.edges_lt i hi
  have : i ∈ N.incident v ↔ Inc N i v := by simp [Net.incident, Inc, hi']
  simp only [this, one_mul]

/-- 次数の行は、等式で成り立つ。 -/
theorem degRow_ev (hN : N.WellFormed) (h : Valid N r) {v : Nat} (hv : v < N.nV) :
    ev (vec N r) (degRow N v).1 = 0 := by
  have hdeg := h.walk.degree
    (fun e he => hN.no_loop _ (edge_mem (h.edges_lt e he))) v
  have hb := h.balance v
  unfold degRow
  simp only [ev_append, ev_cons, ev_nil]
  rw [ev_const (vec N r) (fun i => i) 1, incident_sum h v, vec_p hv, vec_q hv, vec_d, hdeg]
  unfold Route.src Route.dst at hb
  linarith

theorem vertexRows_sat (hN : N.WellFormed) (h : Valid N r) {v : Nat} (hv : v < N.nV) :
    ∀ row ∈ vertexRows N v, Sat (vec N r) row := by
  intro row hrow
  have h0 := degRow_ev hN h hv
  simp only [vertexRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl
  · unfold Sat; rw [h0]; simp [degRow]
  · unfold Sat negRow; simp only [ev_neg, h0]; simp [degRow]
  · have := h.q_le v
    simp only [Sat, ev_cons, ev_nil, vec_q hv, vec_p hv]; linarith
  · have := h.d_le v
    simp only [Sat, ev_cons, ev_nil, vec_d, vec_p hv]; linarith

theorem edgeRows_sat (hN : N.WellFormed) (h : Valid N r) {i : Nat} (hi : i < N.nE) :
    ∀ row ∈ edgeRows N i, Sat (vec N r) row := by
  intro row hrow
  have hb := hN.ends_lt _ (edge_mem hi)
  have key : ∀ v, v < N.nV → (i ∈ r.edges → v ∈ r.verts) →
      Sat (vec N r) ([(i, 1), (N.ip v, -1)], 0) := by
    intro v hv hm
    simp only [Sat, ev_cons, ev_nil, vec_x hi, vec_p hv]
    by_cases hx : i ∈ r.edges
    · rw [ind_pos hx, ind_pos (hm hx)]; simp
    · have := ind_nonneg (v ∈ r.verts)
      rw [ind_neg hx]; linarith
  simp only [edgeRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl
  · exact key _ hb.1 fun hx => (h.walk.ends_mem i hx).1
  · exact key _ hb.2 fun hx => (h.walk.ends_mem i hx).2

theorem sum_add (f g : Nat → Int) (l : List Nat) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_q (N : Net) (r : Route) : ((List.range N.nV).map fun v => vec N r (N.iq v)).sum =
    ((List.range N.nV).map fun v => r.q v).sum := by
  congr 1
  exact List.map_congr_left fun v hv => vec_q (List.mem_range.1 hv)

theorem sum_d (N : Net) (r : Route) : ((List.range N.nV).map fun v => vec N r (N.id v)).sum =
    ((List.range N.nV).map fun v => r.d v).sum := by
  congr 1
  exact List.map_congr_left fun v _ => vec_d v

theorem dsumRow_sat : Sat (vec N r) (dsumRow N) := by
  unfold Sat dsumRow
  simp only [ev_const, sum_d]
  have h2 := sum_range_eq_le N.nV r.dst
  unfold Route.d
  split_ifs
  · linarith
  · simp

theorem endsRow_sat : Sat (vec N r) (endsRow N) := by
  unfold Sat endsRow
  simp only [ev_append, ev_const, sum_d, sum_q]
  have h1 := sum_range_eq_le N.nV r.src
  have h2 := sum_range_eq_le N.nV r.dst
  unfold Route.q Route.d
  by_cases hc : r.Closed <;> by_cases hst : r.dst = r.src
  · simp [hc, hst]
  · simp only [hc, hst, ite_true, ite_false, ne_eq, not_false_eq_true, and_self]; linarith
  · simp only [hc, ite_false, false_and, sum_add]; simp; linarith
  · simp only [hc, ite_false, false_and, sum_add]; simp; linarith

/-- 範囲内の枝の番号の並びでは、値の和は、使った枝の数え上げになる。 -/
theorem sum_x {l : List Nat} (hl : ∀ i ∈ l, i < N.nE) :
    (l.map fun i => vec N r i).sum = (l.map fun i => ind (i ∈ r.edges)).sum := by
  congr 1
  exact List.map_congr_left fun i hi => vec_x (hl i hi)

theorem disjRow_sat (h : Valid N r) {g : List Nat × List Nat} (hg : g ∈ N.disj)
    (h1 : ∀ i ∈ g.1, i < N.nE) (h2 : ∀ i ∈ g.2, i < N.nE) :
    Sat (vec N r) (disjRow g) := by
  unfold Sat disjRow
  simp only [ev_append]
  rw [ev_const (vec N r) (fun i => i), ev_const (vec N r) (fun i => i), sum_x h1, sum_x h2]
  have hn := sum_nonneg' (fun i => ind (i ∈ r.edges)) g.1 fun i _ => ind_nonneg _
  have hl := sum_le_length (fun i => ind (i ∈ r.edges)) g.2 fun i _ => ind_le_one _
  rcases h.disj g hg with ⟨e, he, hr⟩ | ⟨e, he, hr⟩
  · have := le_sum_of_mem (fun i => ind (i ∈ r.edges)) g.1 (fun i _ => ind_nonneg _) he
    simp only [ind_pos hr] at this
    linarith
  · have := sum_lt_length (fun i => ind (i ∈ r.edges)) g.2 (fun i _ => ind_le_one _) he
      (ind_neg hr)
    linarith

theorem exclRow_sat (h : Valid N r) {g : List Nat × List Nat} (hg : g ∈ N.excl)
    (h1 : ∀ i ∈ g.1, i < N.nE) (h2 : ∀ i ∈ g.2, i < N.nE) :
    Sat (vec N r) (exclRow g) := by
  unfold Sat exclRow
  simp only [ev_append]
  rw [ev_const (vec N r) (fun i => i), ev_const (vec N r) (fun i => i), sum_x h1, sum_x h2]
  obtain ⟨hle, hex⟩ := h.excl g hg
  have hl := sum_le_length (fun i => ind (i ∈ r.edges)) g.2 fun i _ => ind_le_one _
  have hb1 : (1 : Int) ≤ ((max 1 g.2.length : Nat) : Int) := by
    exact_mod_cast Nat.le_max_left 1 g.2.length
  have hb2 : (g.2.length : Int) ≤ ((max 1 g.2.length : Nat) : Int) := by
    exact_mod_cast Nat.le_max_right 1 g.2.length
  generalize ((max 1 g.2.length : Nat) : Int) = big at hb1 hb2 ⊢
  by_cases hu : ∃ e ∈ g.1, e ∈ r.edges
  · have hz : (g.2.map fun i => ind (i ∈ r.edges)).sum = 0 := by
      have : (g.2.map fun i => ind (i ∈ r.edges)) = g.2.map fun _ => (0 : Int) :=
        List.map_congr_left fun i hi => ind_neg (hex hu i hi)
      rw [this]; simp
    have hs : (g.1.map fun i => ind (i ∈ r.edges)).sum ≤ 1 := by
      rw [sum_ind_eq_filter]; exact_mod_cast hle
    rw [hz]; nlinarith
  · have hz : (g.1.map fun i => ind (i ∈ r.edges)).sum = 0 := by
      have : (g.1.map fun i => ind (i ∈ r.edges)) = g.1.map fun _ => (0 : Int) :=
        List.map_congr_left fun i hi => ind_neg fun hr => hu ⟨i, hi, hr⟩
      rw [this]; simp
    rw [hz]; linarith

theorem cutRow_sat (h : Valid N r) {c : Cut} (hc : cutOk N c = true) :
    Sat (vec N r) (cutRow N c) := by
  simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hu, hw⟩, hSu⟩, hSw⟩ := hc
  unfold Sat cutRow
  simp only [ev_append, ev_cons, ev_nil]
  rw [ev_const (vec N r) (fun i => i), vec_p hu, vec_p hw,
    sum_x fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1]
  set l := (List.range N.nE).filter
    fun i => c.S.testBit (N.edge i).u != c.S.testBit (N.edge i).v with hl
  have hn := sum_nonneg' (fun i => ind (i ∈ r.edges)) l fun i _ => ind_nonneg _
  have b1 := ind_le_one (c.u ∈ r.verts)
  have b2 := ind_le_one (c.w ∈ r.verts)
  by_cases hboth : c.u ∈ r.verts ∧ c.w ∈ r.verts
  · -- 両方の駅を通るなら、`S` の内と外を結ぶ枝を使っている
    have hcross : ∃ e ∈ r.edges, e ∈ l := by
      by_contra hno
      have hall : ∀ e ∈ r.edges, c.S.testBit (N.edge e).u = c.S.testBit (N.edge e).v := by
        intro e he
        by_contra hd
        exact hno ⟨e, he, List.mem_filter.2 ⟨List.mem_range.2 (h.edges_lt e he), by simpa using hd⟩⟩
      have hconst := h.walk.const (fun v => c.S.testBit v) hall
      have e1 := hconst _ hboth.1
      have e2 := hconst _ hboth.2
      simp only [hSu, hSw] at e1 e2
      rw [← e1] at e2; simp at e2
    obtain ⟨e, he, hel⟩ := hcross
    have := le_sum_of_mem (fun i => ind (i ∈ r.edges)) l (fun i _ => ind_nonneg _) hel
    simp only [ind_pos he] at this
    linarith
  · by_cases hu' : c.u ∈ r.verts
    · rw [ind_neg fun hw' => hboth ⟨hu', hw'⟩]; linarith
    · rw [ind_neg hu']; linarith

/-- 有効な経路から作った値は、線形緩和のすべての行を満たす。 -/
theorem rows_sat (hN : N.WellFormed) (hg : groupsOk N = true) (h : Valid N r) {cuts : List Cut}
    (hc : cuts.all (cutOk N) = true) : ∀ row ∈ rows N cuts, Sat (vec N r) row := by
  have hg' : ∀ g ∈ N.disj ++ N.excl, (∀ i ∈ g.1, i < N.nE) ∧ (∀ i ∈ g.2, i < N.nE) := by
    intro g hmem
    have h1 := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hg g hmem)).1
    have h2 := fun i hi => of_decide_eq_true (List.all_eq_true.1 h1 i hi)
    exact ⟨fun i hi => h2 i (List.mem_append_left _ hi),
      fun i hi => h2 i (List.mem_append_right _ hi)⟩
  intro row hrow
  simp only [rows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range] at hrow
  rcases hrow with ((((⟨v, hv, hr⟩ | ⟨i, hi, hr⟩) | (rfl | rfl)) | ⟨g, hd, rfl⟩) | ⟨g, hd, rfl⟩) |
    ⟨c, hcm, rfl⟩
  · exact vertexRows_sat hN h hv row hr
  · exact edgeRows_sat hN h hi row hr
  · exact endsRow_sat
  · exact dsumRow_sat
  · have := hg' g (List.mem_append_left _ hd); exact disjRow_sat h hd this.1 this.2
  · have := hg' g (List.mem_append_right _ hd); exact exclRow_sat h hd this.1 this.2
  · exact cutRow_sat h (List.all_eq_true.1 hc c hcm)

end Sound

/-! ### 弱双対性

行の番号と双対の係数の並び `ys` について、行の線形結合 `Σ Y_k (行 k)` を作り、目的関数の `D` 倍の上界を示す。
詰めた整数は使わず、行の意味（`ev`）だけで述べる。`Check.lean` の `combine` と `checkLeaf` が
この上界を計算していることは、別に示す。 -/

/-- 係数の並び `l` での変数 `j` の係数（同じ番号が重なれば足す）。 -/
def coef (l : List (Nat × Int)) (j : Nat) : Int := (l.map fun p => if p.1 = j then p.2 else 0).sum

/-- 番号 `k` の行（範囲外なら、常に成り立つ空の行 `0 ≤ 0`）。 -/
def rowAt (rs : List Row) (k : Nat) : Row := rs.getD k ([], 0)

/-- 行の線形結合での変数 `j` の係数 `Σ Y_k a_kj`。 -/
def dualCoef (rs : List Row) (ys : List (Nat × Nat)) (j : Nat) : Int :=
  (ys.map fun p => (p.2 : Int) * coef (rowAt rs p.1).1 j).sum

/-- 行の線形結合の右辺 `Σ Y_k b_k`。 -/
def dualRhs (rs : List Row) (ys : List (Nat × Nat)) : Int :=
  (ys.map fun p => (p.2 : Int) * (rowAt rs p.1).2).sum

/-- 残りの係数 `R_j = D c_j - Σ Y_k a_kj`。 -/
def resid (D : Nat) (c : Nat → Int) (rs : List Row) (ys : List (Nat × Nat)) (j : Nat) : Int :=
  (D : Int) * c j - dualCoef rs ys j

theorem sum_map_add' (f g : Nat → Int) (l : List Nat) :
    (l.map fun j => f j + g j).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_mul' (a : Int) (f : Nat → Int) (l : List Nat) :
    (l.map fun j => a * f j).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_le' (f g : Nat → Int) (l : List Nat) (h : ∀ j ∈ l, f j ≤ g j) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun j hj => h j (by simp [hj])
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_single (f : Nat → Int) (k : Nat) (l : List Nat) (hl : l.Nodup) (hk : k ∈ l) :
    (l.map fun j => if k = j then f j else 0).sum = f k := by
  induction l with
  | nil => simp at hk
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hka : k = a
    · subst hka
      have h0 : (l.map fun j => if k = j then f j else 0) = l.map fun _ => (0 : Int) :=
        List.map_congr_left fun j hj => ite_eq_right fun h : k = j => ha (h ▸ hj)
      rw [h0]; simp
    · rw [ite_eq_right hka, ih hl ((List.mem_cons.1 hk).resolve_left hka)]; simp

/-- 行の値を、変数ごとの係数の和に直す。 -/
theorem ev_eq_coef (z : Nat → Int) (n : Nat) (l : List (Nat × Int)) (h : ∀ p ∈ l, p.1 < n) :
    ev z l = ((List.range n).map fun j => coef l j * z j).sum := by
  induction l with
  | nil => simp [ev, coef]
  | cons p l ih =>
    have h1 : (fun j => coef (p :: l) j * z j) =
        fun j => (if p.1 = j then p.2 * z j else 0) + coef l j * z j := by
      funext j; simp only [coef, List.map_cons, List.sum_cons]; split_ifs <;> ring
    rw [ev_cons, ih fun q hq => h q (by simp [hq]), h1, sum_map_add',
      sum_single (fun j => p.2 * z j) p.1 _ List.nodup_range (List.mem_range.2 (h p (by simp)))]

theorem rowAt_mem (rs : List Row) (k : Nat) : rowAt rs k ∈ rs ∨ rowAt rs k = ([], 0) := by
  unfold rowAt
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < rs.length
  · left; rw [List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
  · right; rw [List.getElem?_eq_none (by omega)]; rfl

/-- 行をすべて満たすなら、0 以上の係数による線形結合も満たす。 -/
theorem dual_comb_le (z : Nat → Int) (n : Nat) (rs : List Row) (hs : ∀ r ∈ rs, Sat z r)
    (hv : ∀ r ∈ rs, ∀ p ∈ r.1, p.1 < n) (ys : List (Nat × Nat)) :
    ((List.range n).map fun j => dualCoef rs ys j * z j).sum ≤ dualRhs rs ys := by
  induction ys with
  | nil => simp [dualCoef, dualRhs]
  | cons p ys ih =>
    have hrow : Sat z (rowAt rs p.1) ∧ ∀ q ∈ (rowAt rs p.1).1, q.1 < n := by
      rcases rowAt_mem rs p.1 with hm | h0
      · exact ⟨hs _ hm, hv _ hm⟩
      · rw [h0]; simp [Sat, ev]
    have h1 : (fun j => dualCoef rs (p :: ys) j * z j) =
        fun j => (p.2 : Int) * (coef (rowAt rs p.1).1 j * z j) + dualCoef rs ys j * z j := by
      funext j; simp only [dualCoef, List.map_cons, List.sum_cons]; ring
    have h2 : dualRhs rs (p :: ys) = (p.2 : Int) * (rowAt rs p.1).2 + dualRhs rs ys := by
      simp [dualRhs]
    rw [h1, h2, sum_map_add', sum_map_mul', ← ev_eq_coef z n _ hrow.2]
    have h3 := mul_le_mul_of_nonneg_left hrow.1 (Int.natCast_nonneg p.2)
    linarith

/-- 目的関数の `D` 倍は、`Σ Y_k b_k` と残りの係数の寄与の和で抑えられる。 -/
theorem cost_le_resid (z c : Nat → Int) (n D : Nat) (rs : List Row) (hs : ∀ r ∈ rs, Sat z r)
    (hv : ∀ r ∈ rs, ∀ p ∈ r.1, p.1 < n) (ys : List (Nat × Nat)) :
    (D : Int) * ((List.range n).map fun j => c j * z j).sum ≤
      dualRhs rs ys + ((List.range n).map fun j => resid D c rs ys j * z j).sum := by
  have h1 := dual_comb_le z n rs hs hv ys
  have h2 : (fun j => (D : Int) * (c j * z j)) =
      fun j => dualCoef rs ys j * z j + resid D c rs ys j * z j := by
    funext j; unfold resid; ring
  rw [← sum_map_mul', h2, sum_map_add']
  linarith

/-- 弱双対性。`z` が行をすべて満たし、各変数が下限 `lo` と上限 `hi` の間にあるなら、
目的関数の `D` 倍は `Σ Y_k b_k + Σ_j max (R_j * hi j) (R_j * lo j)` 以下である。 -/
theorem weak_duality (z c lo hi : Nat → Int) (n D : Nat) (rs : List Row)
    (hs : ∀ r ∈ rs, Sat z r) (hv : ∀ r ∈ rs, ∀ p ∈ r.1, p.1 < n)
    (hb : ∀ j < n, lo j ≤ z j ∧ z j ≤ hi j) (ys : List (Nat × Nat)) :
    (D : Int) * ((List.range n).map fun j => c j * z j).sum ≤
      dualRhs rs ys + ((List.range n).map fun j =>
        max (resid D c rs ys j * hi j) (resid D c rs ys j * lo j)).sum := by
  refine (cost_le_resid z c n D rs hs hv ys).trans (add_le_add_right (sum_map_le' _ _ _ ?_) _)
  intro j hj
  obtain ⟨h1, h2⟩ := hb j (List.mem_range.1 hj)
  rcases le_total 0 (resid D c rs ys j) with hr | hr
  · exact (mul_le_mul_of_nonneg_left h2 hr).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonpos_left h1 hr).trans (le_max_right _ _)

/-- 弱双対性を、検査器が計算する形で述べたもの。`H j` は変数 `j` の上限が 1 であること、
`L j` は下限が 1 であることを表す（そうでなければ上限、下限は 0）。
上限 1 の変数の正の係数の和と、下限 1 の変数の負の係数の和が、上界に加わる。 -/
theorem weak_duality_bits (z c : Nat → Int) (H L : Nat → Bool) (n D : Nat) (rs : List Row)
    (hs : ∀ r ∈ rs, Sat z r) (hv : ∀ r ∈ rs, ∀ p ∈ r.1, p.1 < n)
    (hb : ∀ j < n, (if L j then 1 else 0) ≤ z j ∧ z j ≤ (if H j then 1 else 0))
    (ys : List (Nat × Nat)) :
    (D : Int) * ((List.range n).map fun j => c j * z j).sum ≤
      dualRhs rs ys +
        ((List.range n).map fun j => if H j then max (resid D c rs ys j) 0 else 0).sum +
        ((List.range n).map fun j => if L j then min (resid D c rs ys j) 0 else 0).sum := by
  refine (weak_duality z c _ _ n D rs hs hv hb ys).trans ?_
  rw [add_assoc, ← sum_map_add']
  refine add_le_add_right (sum_map_le' _ _ _ ?_) _
  intro j hj
  have h := hb j (List.mem_range.1 hj)
  cases hH : H j <;> cases hL : L j <;> simp only [hH, hL] at h ⊢ <;> simp at h ⊢
  -- 残るのは、上限 0 と下限 1 が重なる、あり得ない場合だけ
  omega

section Leaf
variable {N : Net} {r : Route}

theorem mem_incident_lt {v i : Nat} (h : i ∈ N.incident v) : i < N.nE :=
  List.mem_range.1 (List.mem_filter.1 h).1

/-- 線形緩和の行に現れる変数の番号は、すべて範囲内にある。 -/
theorem rows_lt (hN : N.WellFormed) (hg : groupsOk N = true) {cuts : List Cut}
    (hc : cuts.all (cutOk N) = true) : ∀ row ∈ rows N cuts, ∀ p ∈ row.1, p.1 < N.nVar := by
  have hg' : ∀ g ∈ N.disj ++ N.excl, ∀ i ∈ g.1 ++ g.2, i < N.nE := fun g hm i hi =>
    of_decide_eq_true
      (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hg g hm)).1 i hi)
  have hdeg : ∀ v < N.nV, ∀ p ∈ (degRow N v).1, p.1 < N.nVar := by
    intro v hv p hp
    simp only [degRow, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨i, hi, rfl⟩ | rfl | rfl | rfl
    · have := mem_incident_lt hi; simp only [Net.nVar]; omega
    all_goals simp only [Net.nVar, Net.ip, Net.iq, Net.id]; omega
  intro row hrow p hp
  simp only [rows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range] at hrow
  rcases hrow with ((((⟨v, hv, hr⟩ | ⟨i, hi, hr⟩) | (rfl | rfl)) | ⟨g, hd, rfl⟩) | ⟨g, hd, rfl⟩) |
    ⟨c, hcm, rfl⟩
  · simp only [vertexRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hdeg v hv p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hdeg v hv q hq
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Net.nVar, Net.ip, Net.iq, Net.id] <;> omega
  · have he : N.edge i ∈ N.edges := by
      have hi' : i < N.edges.length := hi
      unfold Net.edge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact List.getElem_mem hi'
    have hlt := hN.ends_lt _ he
    simp only [edgeRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      rcases hp with rfl | rfl <;> simp only [Net.nVar, Net.ip] <;> omega
  · simp only [endsRow, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp only [Net.nVar, Net.iq, Net.id] <;> omega
  · simp only [dsumRow, List.mem_map, List.mem_range] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    simp only [Net.nVar, Net.id]; omega
  · have h1 := hg' g (List.mem_append_left _ hd)
    simp only [disjRow, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      have := h1 i (by simp [hi]) <;> simp only [Net.nVar] <;> omega
  · have h1 := hg' g (List.mem_append_right _ hd)
    simp only [exclRow, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      have := h1 i (by simp [hi]) <;> simp only [Net.nVar] <;> omega
  · have h1 := List.all_eq_true.1 hc c hcm
    simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [cutRow, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨i, hi, rfl⟩ | rfl | rfl <;> simp only [Net.nVar, Net.ip] <;> omega

/-- 目的関数を全変数にわたって足しても、経路の長さになる（枝以外の変数の係数は 0）。 -/
theorem cost_vec_all (h : Valid N r) :
    ((List.range N.nVar).map fun j => N.cost j * vec N r j).sum = (r.length N : Int) := by
  rw [← cost_vec h, Net.nVar, List.range_add, List.map_append, List.sum_append]
  have h0 : ((List.range (3 * N.nV)).map (N.nE + ·)).map (fun j => N.cost j * vec N r j) =
      (List.range (3 * N.nV)).map fun _ => (0 : Int) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => by simp [Net.cost]
  rw [h0]; simp

/-- 葉での上界。有効な経路 `r` の値が、葉までの分枝で決まる下限 `L` と上限 `H` に合うなら、
その長さの `D` 倍は双対の係数 `ys` から計算した上界以下である。 -/
theorem leaf_bound (hN : N.WellFormed) (hg : groupsOk N = true) (h : Valid N r)
    {cuts : List Cut} (hc : cuts.all (cutOk N) = true) (D : Nat) (H L : Nat → Bool)
    (hH : ∀ j < N.nVar, H j = false → vec N r j = 0)
    (hL : ∀ j < N.nVar, L j = true → vec N r j = 1) (ys : List (Nat × Nat)) :
    (D : Int) * r.length N ≤
      dualRhs (rows N cuts) ys +
        ((List.range N.nVar).map fun j =>
          if H j then max (resid D N.cost (rows N cuts) ys j) 0 else 0).sum +
        ((List.range N.nVar).map fun j =>
          if L j then min (resid D N.cost (rows N cuts) ys j) 0 else 0).sum := by
  rw [← cost_vec_all h]
  refine weak_duality_bits (vec N r) N.cost H L N.nVar D (rows N cuts) (rows_sat hN hg h hc)
    (rows_lt hN hg hc) ?_ ys
  intro j hj
  obtain ⟨h0, h1⟩ := vec_bounds h j
  constructor
  · split_ifs with hl
    · rw [hL j hj hl]
    · exact h0
  · split_ifs with hh
    · exact h1
    · rw [hH j hj (by simpa using hh)]

end Leaf

end LongestTicket
