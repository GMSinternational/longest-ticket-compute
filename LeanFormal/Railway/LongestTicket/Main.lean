/-
# 最長片道切符：主定理

* `check_sound`：検査器が証明書を受け入れれば、有効な経路の長さは、どれも証明書の `T` より小さい。
* `isLongest_of_check`：さらに、長さがちょうど `T - 1` の有効な経路があれば、それは最長である。

主張を読むのに要る定義は、`Spec.lean` と、下の `IsLongest` だけである。
-/
import LeanFormal.Railway.LongestTicket.Packed

namespace LongestTicket

/-- 経路 `r` は最長：`r` は有効で、有効な経路の長さは、どれも `r` の長さ以下である。 -/
def IsLongest (N : Net) (r : Route) : Prop :=
  Valid N r ∧ ∀ r' : Route, Valid N r' → r'.length N ≤ r.length N

/-! ### 節でのマスクの更新 -/

theorem num_or {W n : Nat} (hW : 0 < W) {d e : Nat → Nat} (hd : ∀ j < n, d j < 2 ^ W)
    (he : ∀ j < n, e j < 2 ^ W) : num W d n ||| num W e n = num W (fun j => d j ||| e j) n := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, num_testBit hW hd, num_testBit hW he,
    num_testBit hW fun j hj => Nat.or_lt_two_pow (hd j hj) (he j hj)]
  rw [Nat.testBit_or]
  cases decide (t < W * n) <;> simp

/-- 桁 `j` だけのマスク。 -/
theorem mask_single (W : Nat) {j : Nat} : ∀ {n : Nat}, j < n →
    mask W n (fun i => decide (i = j)) = (2 ^ W - 1) * 2 ^ (W * j)
  | n + 1, h => by
    unfold mask
    rw [num]
    by_cases hj : j = n
    · subst hj
      have h0 : ∀ m ≤ j, num W (fun i => if decide (i = j) then 2 ^ W - 1 else 0) m = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have : m ≠ j := by omega
          rw [num, ih (by omega)]; simp [this]
      rw [h0 j (Nat.le_refl j)]; simp [Nat.mul_comm]
    · have h1 := mask_single W (show j < n by omega)
      unfold mask at h1
      have : n ≠ j := fun h => hj h.symm
      rw [h1]; simp [this]

theorem mask_true (W n : Nat) : mask W n (fun _ => true) = 2 ^ (W * n) - 1 := by
  rw [← num_full]; rfl

theorem mask_false (W : Nat) : ∀ n, mask W n (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by
    have h := mask_false W n
    unfold mask at h ⊢
    rw [num, h]; simp

/-- 変数 `j` を 0 に固定すると、上限のマスクから桁 `j` が消える。 -/
theorem mask_erase {W n j : Nat} (hW : 0 < W) (hj : j < n) (H : Nat → Bool) :
    mask W n H &&& ((2 ^ (W * n) - 1) ^^^ ((2 ^ W - 1) * 2 ^ (W * j))) =
      mask W n (fun i => H i && !decide (i = j)) := by
  rw [← mask_single W hj, ← mask_true]
  unfold mask
  rw [num_xor hW (fun i _ => mask_lt W _) (fun i _ => mask_lt W _),
    num_and hW (fun i _ => mask_lt W _)
      (fun i _ => Nat.xor_lt_two_pow (mask_lt W _) (mask_lt W _))]
  refine num_congr fun i _ => ?_
  by_cases h : i = j <;> cases hH : H i <;> simp [h, hH]

/-- 変数 `j` を 1 に固定すると、下限のマスクに桁 `j` が加わる。 -/
theorem mask_insert {W n j : Nat} (hW : 0 < W) (hj : j < n) (L : Nat → Bool) :
    mask W n L ||| ((2 ^ W - 1) * 2 ^ (W * j)) = mask W n (fun i => L i || decide (i = j)) := by
  rw [← mask_single W hj]
  unfold mask
  rw [num_or hW (fun i _ => mask_lt W _) (fun i _ => mask_lt W _)]
  refine num_congr fun i _ => ?_
  by_cases h : i = j <;> cases hL : L i <;> simp [h, hL]

/-! ### 木の帰納法と主定理 -/

section Main
variable {N : Net} {r : Route}

/-- 木の検査に通れば、上限 `H` と下限 `L` に合う有効な経路の長さは `T` より小さい。 -/
theorem checkTree_sound (hN : N.WellFormed) (c : Cert) (hK : c.K + 1 ≤ c.W)
    (hn : N.nVar * 2 ^ (c.W - c.K) < 2 ^ c.W - 1) (hg : groupsOk N = true)
    (hc : c.cuts.all (cutOk N) = true) (h : Valid N r) : ∀ (t : Tree) (H L : Nat → Bool),
    (∀ j < N.nVar, H j = false → vec N r j = 0) → (∀ j < N.nVar, L j = true → vec N r j = 1) →
    checkTree (mkCtx N c) (mask c.W N.nVar H) (mask c.W N.nVar L) t = true →
    r.length N < c.T := by
  intro t
  induction t with
  | leaf ys =>
    intro H L hH hL ht
    exact checkLeaf_sound hN c hK hn hg hc h H L hH hL ys ht
  | node j t0 t1 ih0 ih1 =>
    intro H L hH hL ht
    have hW : 0 < c.W := by omega
    have h1 := Bool.and_eq_true_iff.1 ht
    have h2 := Bool.and_eq_true_iff.1 h1.1
    have hj : j < N.nVar := of_decide_eq_true h2.1
    have ht0 : checkTree (mkCtx N c) (mask c.W N.nVar H &&&
        ((2 ^ (c.W * N.nVar) - 1) ^^^ ((2 ^ c.W - 1) * 2 ^ (c.W * j))))
        (mask c.W N.nVar L) t0 = true := h2.2
    have ht1 : checkTree (mkCtx N c) (mask c.W N.nVar H)
        (mask c.W N.nVar L ||| ((2 ^ c.W - 1) * 2 ^ (c.W * j))) t1 = true := h1.2
    rw [mask_erase hW hj] at ht0
    rw [mask_insert hW hj] at ht1
    -- 有効な経路の変数の値は 0 か 1 なので、どちらかの枝に入る
    have hz : vec N r j = 0 ∨ vec N r j = 1 := by
      have := vec_bounds h j; omega
    rcases hz with hz | hz
    · refine ih0 _ L (fun i hi hHi => ?_) hL ht0
      by_cases hij : i = j
      · rw [hij]; exact hz
      · exact hH i hi (by simpa [hij] using hHi)
    · refine ih1 H _ hH (fun i hi hLi => ?_) ht1
      by_cases hij : i = j
      · rw [hij]; exact hz
      · exact hL i hi (by simpa [hij] using hLi)

/-- 検査器の正しさ：証明書の検査に通れば、有効な経路の長さは、どれも `T` より小さい。 -/
theorem check_sound (hN : N.WellFormed) {c : Cert} (hcheck : check N c = true)
    (h : Valid N r) : r.length N < c.T := by
  have h1 := Bool.and_eq_true_iff.1 hcheck
  have h2 := Bool.and_eq_true_iff.1 h1.1
  have h3 := Bool.and_eq_true_iff.1 h2.1
  have h4 := Bool.and_eq_true_iff.1 h3.1
  have hK : c.K + 1 ≤ c.W := of_decide_eq_true h4.1
  have hn : N.nVar * 2 ^ (c.W - c.K) < 2 ^ c.W - 1 := of_decide_eq_true h4.2
  have ht : checkTree (mkCtx N c) (2 ^ (c.W * N.nVar) - 1) 0 c.tree = true := h1.2
  rw [← mask_true, ← mask_false c.W N.nVar] at ht
  exact checkTree_sound hN c hK hn h3.2 h2.2 h c.tree _ _ (by simp) (by simp) ht

/-- 主定理：検査に通る証明書と、長さが `T - 1` の有効な経路があれば、その経路は最長である。 -/
theorem isLongest_of_check (hN : N.WellFormed) {c : Cert} (hcheck : check N c = true)
    (h : Valid N r) (hT : r.length N + 1 = c.T) : IsLongest N r :=
  ⟨h, fun _ h' => by have := check_sound hN hcheck h'; omega⟩

end Main

/-! ### 具体的な路線網での判定 -/

instance (e : Edge) (a b : Nat) : Decidable (Joins e a b) := by unfold Joins; infer_instance

instance (N : Net) : Decidable N.WellFormed :=
  decidable_of_iff ((∀ e ∈ N.edges, e.u < N.nV ∧ e.v < N.nV) ∧ ∀ e ∈ N.edges, e.u ≠ e.v)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.ends_lt, h.no_loop⟩⟩

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
instance (N : Net) (r : Route) : Decidable (Valid N r) :=
  decidable_of_iff (r.edges ≠ [] ∧ r.verts.length = r.edges.length + 1 ∧
      (∀ e ∈ r.edges, e < N.edges.length) ∧
      (∀ i < r.edges.length,
        Joins (N.edge (r.edges.getD i 0)) (r.verts.getD i 0) (r.verts.getD (i + 1) 0)) ∧
      r.edges.Nodup ∧ r.verts.dropLast.Nodup ∧
      (∀ g ∈ N.disj, (∃ e ∈ g.1, e ∈ r.edges) ∨ (∃ e ∈ g.2, e ∉ r.edges)) ∧
      ∀ g ∈ N.excl, (g.1.filter (· ∈ r.edges)).length ≤ 1 ∧
        ((∃ e ∈ g.1, e ∈ r.edges) → ∀ e ∈ g.2, e ∉ r.edges))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩,
     fun h => ⟨h.nonempty, h.length_verts, h.edges_lt, h.joins, h.edges_nodup, h.verts_nodup,
      h.disj, h.excl⟩⟩

end LongestTicket
