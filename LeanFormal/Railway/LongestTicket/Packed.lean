/-
# 最長片道切符：詰めた整数の計算が、弱双対性の上界に一致すること

検査器の `checkLeaf` は、行の係数を基数 `2^W` の1つの整数に詰めて上界を計算する。
この計算の値が、`Sound.lean` の `leaf_bound` の上界に等しいことを示す。

* `combine_spec`：`combine` は、双対の係数による行の和、右辺の和、係数の和を返す。
* `num`：桁の並びから作る整数。論理積、排他的論理和、`2^W - 1` での剰余を、桁ごとの計算に直す。
* `sumPos_eq`、`sumNeg_eq`：検査器の2つの和は、残りの係数 `R_j` の正の部分と負の部分の和に等しい。
* `checkLeaf_bound`：葉の検査に通れば、`leaf_bound` の上界は `D * T` より小さい。
* `checkLeaf_sound`：葉の検査に通れば、その葉の条件に合う有効な経路の長さは `T` より小さい。
-/
import LeanFormal.Railway.LongestTicket.Sound
import Mathlib.Data.Nat.ModEq

namespace LongestTicket

/-! ### 桁の並びから作る整数 -/

/-- 桁 `d 0, …, d (n-1)` を基数 `2^W` で並べた整数。 -/
def num (W : Nat) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ (W * n) * d n + num W d n

theorem num_lt {W : Nat} {d : Nat → Nat} : ∀ {n : Nat}, (∀ j < n, d j < 2 ^ W) →
    num W d n < 2 ^ (W * n)
  | 0, _ => by simp [num]
  | n + 1, h => by
    have h1 := num_lt (n := n) fun j hj => h j (by omega)
    have h2 := Nat.mul_le_mul_left (2 ^ (W * n)) (h n (by omega))
    have h3 : 2 ^ (W * (n + 1)) = 2 ^ (W * n) * 2 ^ W := by rw [← pow_add, Nat.mul_succ]
    rw [num, h3]
    rw [Nat.mul_succ] at h2
    omega

theorem num_testBit {W : Nat} (hW : 0 < W) {d : Nat → Nat} : ∀ {n : Nat},
    (∀ j < n, d j < 2 ^ W) → ∀ t, (num W d n).testBit t =
      (decide (t < W * n) && (d (t / W)).testBit (t % W))
  | 0, _, t => by simp [num]
  | n + 1, h, t => by
    have hl : ∀ j < n, d j < 2 ^ W := fun j hj => h j (by omega)
    rw [num, Nat.testBit_two_pow_mul_add _ (num_lt hl)]
    have hm : W * (n + 1) = W * n + W := Nat.mul_succ W n
    by_cases h1 : t < W * n
    · rw [ite_eq_left h1, num_testBit hW hl]
      have h2 : t < W * (n + 1) := by omega
      simp [h1, h2]
    · rw [ite_eq_right h1]
      by_cases h2 : t < W * (n + 1)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h1)
        have hi : i < W := by omega
        have e1 : (W * n + i) / W = n := by
          rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hi]; rfl
        have e2 : (W * n + i) % W = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
        rw [e1, e2]; simp [h2]
      · have h3 : d n < 2 ^ (t - W * n) :=
          (h n (by omega)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow h3]; simp [h2]

theorem num_congr {W : Nat} {d e : Nat → Nat} : ∀ {n : Nat}, (∀ j < n, d j = e j) →
    num W d n = num W e n
  | 0, _ => rfl
  | n + 1, h => by
    rw [num, num, h n (by omega), num_congr fun j hj => h j (by omega)]

theorem num_and {W n : Nat} (hW : 0 < W) {d e : Nat → Nat} (hd : ∀ j < n, d j < 2 ^ W)
    (he : ∀ j < n, e j < 2 ^ W) : num W d n &&& num W e n = num W (fun j => d j &&& e j) n := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, num_testBit hW hd, num_testBit hW he,
    num_testBit hW fun j hj => Nat.and_lt_two_pow _ (he j hj)]
  rw [Nat.testBit_and]
  cases decide (t < W * n) <;> simp

theorem num_xor {W n : Nat} (hW : 0 < W) {d e : Nat → Nat} (hd : ∀ j < n, d j < 2 ^ W)
    (he : ∀ j < n, e j < 2 ^ W) : num W d n ^^^ num W e n = num W (fun j => d j ^^^ e j) n := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, num_testBit hW hd, num_testBit hW he,
    num_testBit hW fun j hj => Nat.xor_lt_two_pow (hd j hj) (he j hj)]
  rw [Nat.testBit_xor]
  cases decide (t < W * n) <;> simp

theorem num_mul (W : Nat) (d : Nat → Nat) (a : Nat) : ∀ n, num W d n * a = num W (fun j => d j * a) n
  | 0 => by simp [num]
  | n + 1 => by rw [num, num, ← num_mul W d a n]; ring

/-- すべての桁が `2^W - 1` の整数。 -/
theorem num_full (W : Nat) : ∀ n, num W (fun _ => 2 ^ W - 1) n = 2 ^ (W * n) - 1
  | 0 => by simp [num]
  | n + 1 => by
    have h3 : 2 ^ (W * (n + 1)) = 2 ^ (W * n) * 2 ^ W := by rw [← pow_add, Nat.mul_succ]
    have h1 : 0 < 2 ^ (W * n) := Nat.pow_pos (by omega)
    have h2 : 0 < 2 ^ W := Nat.pow_pos (by omega)
    have h4 := Nat.mul_le_mul_left (2 ^ (W * n)) h2
    rw [num, num_full W n, h3, Nat.mul_sub]
    simp only [Nat.mul_one, Nat.succ_eq_add_one, Nat.zero_add] at h4 ⊢
    omega

theorem rep_eq {W : Nat} (hW : 0 < W) (n : Nat) : rep W n = num W (fun _ => 1) n := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  unfold rep
  rw [← num_full W n]
  have h := num_mul W (fun _ => 1) (2 ^ W - 1) n
  simp only [Nat.one_mul] at h
  rw [← h, Nat.mul_div_cancel _ (by omega)]

theorem num_mod (W : Nat) (d : Nat → Nat) : ∀ n,
    num W d n ≡ ((List.range n).map d).sum [MOD 2 ^ W - 1]
  | 0 => by simp [num, Nat.ModEq.refl]
  | n + 1 => by
    have h1 : 1 ≡ 2 ^ W [MOD 2 ^ W - 1] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).2 (dvd_refl _)
    have h2 : 2 ^ (W * n) ≡ 1 [MOD 2 ^ W - 1] := by
      have := (h1.symm).pow n
      rwa [← pow_mul, one_pow] at this
    have h3 := (h2.mul_right (d n)).add (num_mod W d n)
    rw [num, List.range_succ, List.map_append, List.sum_append]
    simpa [Nat.add_comm] using h3

theorem sum_le_mul (d : Nat → Nat) (a : Nat) (l : List Nat) (h : ∀ j ∈ l, d j ≤ a) :
    (l.map d).sum ≤ l.length * a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1 := h b (by simp)
    have h2 := ih fun j hj => h j (by simp [hj])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

/-- 桁の和が `2^W - 1` より小さければ、剰余は桁の和に等しい。 -/
theorem num_mod_eq {W n a : Nat} {d : Nat → Nat} (h : ∀ j < n, d j ≤ a)
    (hn : n * a < 2 ^ W - 1) : num W d n % (2 ^ W - 1) = ((List.range n).map d).sum := by
  have h1 := sum_le_mul d a (List.range n) fun j hj => h j (List.mem_range.1 hj)
  rw [List.length_range] at h1
  have h2 : num W d n % (2 ^ W - 1) = ((List.range n).map d).sum % (2 ^ W - 1) := num_mod W d n
  rw [h2, Nat.mod_eq_of_lt (by omega)]

theorem num_cast (W : Nat) (d : Nat → Nat) : ∀ n, ((num W d n : Nat) : Int) =
    ((List.range n).map fun j => (d j : Int) * pow2 (W * j)).sum
  | 0 => by simp [num]
  | n + 1 => by
    rw [num, List.range_succ, List.map_append, List.sum_append, ← num_cast W d n]
    simp [pow2]; ring

/-! ### 桁ごとの計算 -/

theorem and_mask {W x : Nat} (hx : x < 2 ^ W) (c : Bool) :
    x &&& (if c then 2 ^ W - 1 else 0) = if c then x else 0 := by
  cases c
  · simp
  · simp [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- `X j` が成り立つ桁だけを `2^W - 1` にしたマスク。 -/
def mask (W n : Nat) (X : Nat → Bool) : Nat := num W (fun j => if X j then 2 ^ W - 1 else 0) n

theorem mask_lt (W : Nat) (c : Bool) : (if c then 2 ^ W - 1 else 0) < 2 ^ W := by
  have : 0 < 2 ^ W := Nat.pow_pos (by omega)
  split <;> omega

theorem num_and_mask {W n : Nat} (hW : 0 < W) {d : Nat → Nat} (hd : ∀ j < n, d j < 2 ^ W)
    (X : Nat → Bool) : num W d n &&& mask W n X = num W (fun j => if X j then d j else 0) n := by
  unfold mask
  rw [num_and hW hd fun j _ => mask_lt W (X j)]
  exact num_congr fun j hj => and_mask (hd j hj) (X j)

theorem top_bit {b d : Nat} (h : d < 2 ^ (b + 1)) : d.testBit b = decide (2 ^ b ≤ d) := by
  by_cases h1 : 2 ^ b ≤ d
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
    have he : e < 2 ^ b := by rw [Nat.pow_succ] at h; omega
    have := Nat.testBit_two_pow_mul_add 1 he b
    rw [Nat.mul_one] at this
    rw [this]; simp
  · rw [Nat.testBit_lt_two_pow (by omega)]; simp [h1]

/-- 桁の上位ビットを取り出す。 -/
theorem shift_and_one {W n b : Nat} (hb : b < W) {d : Nat → Nat} (hd : ∀ j < n, d j < 2 ^ W) :
    (num W d n >>> b) &&& num W (fun _ => 1) n =
      num W (fun j => if (d j).testBit b then 1 else 0) n := by
  have hW : 0 < W := by omega
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_shiftRight, num_testBit hW hd,
    num_testBit hW fun _ _ => h1, num_testBit hW fun j _ => by split <;> omega]
  by_cases ht : t < W * n
  swap
  · simp [ht]
  have hdm := Nat.div_add_mod t W
  by_cases h0 : t % W = 0
  · have hq : t / W < n := Nat.div_lt_of_lt_mul ht
    have e0 : b + t = W * (t / W) + b := by omega
    have e1 : (b + t) / W = t / W := by
      rw [e0, Nat.mul_add_div hW, Nat.div_eq_of_lt hb]; rfl
    have e2 : (b + t) % W = b := by rw [e0, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have h2 : b + t < W * n := by
      have := Nat.mul_le_mul_left W hq
      rw [Nat.mul_succ] at this; omega
    rw [e1, e2, h0]
    cases (d (t / W)).testBit b <;> simp [h2, ht]
  · have h2 : Nat.testBit 1 (t % W) = false :=
      Nat.testBit_lt_two_pow (Nat.one_lt_two_pow h0)
    cases (d (t / W)).testBit b <;> simp [h2]

theorem sum_cast_sub (B : Nat) (e1 e2 : Nat → Nat) (f : Nat → Int) (l : List Nat)
    (h : ∀ j ∈ l, (e1 j : Int) - B * e2 j = f j) :
    (((l.map e1).sum : Nat) : Int) - ((B * (l.map e2).sum : Nat) : Int) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun j hj => h j (by simp [hj])
    simp only [List.map_cons, List.sum_cons]
    push_cast at h2 ⊢
    rw [← h1, ← h2]; ring

/-- 検査器の `sumPos`。 -/
def sumPosOf (W b one g H : Nat) : Int :=
  (((g &&& (((g >>> b) &&& one) * (2 ^ W - 1)) &&& H) % (2 ^ W - 1) : Nat) : Int) -
    ((2 ^ b * ((((g >>> b) &&& one) &&& H) % (2 ^ W - 1)) : Nat) : Int)

/-- 検査器の `sumNeg`。 -/
def sumNegOf (W b one all g L : Nat) : Int :=
  (((g &&& (all ^^^ (((g >>> b) &&& one) * (2 ^ W - 1))) &&& L) % (2 ^ W - 1) : Nat) : Int) -
    ((2 ^ b * (((one ^^^ ((g >>> b) &&& one)) &&& L) % (2 ^ W - 1)) : Nat) : Int)

section Digits
variable {W b n : Nat} {R : Nat → Int}

/-- 桁：`R_j + 2^b`。 -/
def digit (b : Nat) (R : Nat → Int) (j : Nat) : Nat := (R j + ((2 ^ b : Nat) : Int)).toNat

theorem digit_cast (hR : ∀ j < n, (R j).natAbs < 2 ^ b) {j : Nat} (hj : j < n) :
    (digit b R j : Int) = R j + ((2 ^ b : Nat) : Int) := by
  have := hR j hj
  unfold digit; omega

theorem digit_lt (hR : ∀ j < n, (R j).natAbs < 2 ^ b) {j : Nat} (hj : j < n) :
    digit b R j < 2 ^ (b + 1) := by
  have h1 := hR j hj
  rw [Nat.pow_succ]
  unfold digit; omega

theorem digit_bit (hR : ∀ j < n, (R j).natAbs < 2 ^ b) {j : Nat} (hj : j < n) :
    (digit b R j).testBit b = decide (0 ≤ R j) := by
  rw [top_bit (digit_lt hR hj)]
  have h1 := digit_cast hR hj
  congr 1; apply propext; omega

theorem digit_ltW (hb : b < W) (hR : ∀ j < n, (R j).natAbs < 2 ^ b) :
    ∀ j < n, digit b R j < 2 ^ W := fun _ hj =>
  (digit_lt hR hj).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

theorem pos_eq (hb : b < W) (hR : ∀ j < n, (R j).natAbs < 2 ^ b) :
    (num W (digit b R) n >>> b) &&& num W (fun _ => 1) n =
      num W (fun j => if decide (0 ≤ R j) then 1 else 0) n := by
  rw [shift_and_one hb (digit_ltW hb hR)]
  exact num_congr fun j hj => by rw [digit_bit hR hj]

theorem mpos_eq (W n : Nat) (X : Nat → Bool) :
    num W (fun j => if X j then 1 else 0) n * (2 ^ W - 1) = mask W n X := by
  rw [num_mul]
  exact num_congr fun j _ => by cases X j <;> simp

theorem sumPos_eq (hb : b < W) (hR : ∀ j < n, (R j).natAbs < 2 ^ b)
    (hn : n * 2 ^ (b + 1) < 2 ^ W - 1) (H : Nat → Bool) :
    sumPosOf W b (num W (fun _ => 1) n) (num W (digit b R) n) (mask W n H) =
      ((List.range n).map fun j => if H j then max (R j) 0 else 0).sum := by
  have hW : 0 < W := by omega
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have hd := digit_ltW hb hR
  have hB : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
  unfold sumPosOf
  rw [pos_eq hb hR, mpos_eq, num_and_mask hW hd,
    num_and_mask hW (fun j hj => by have := hd j hj; split <;> omega),
    num_and_mask hW (fun j _ => by split <;> omega),
    num_mod_eq (a := 2 ^ (b + 1)) (fun j hj => by have := digit_lt hR hj; split_ifs <;> omega) hn,
    num_mod_eq (a := 2 ^ (b + 1)) (fun j _ => by split_ifs <;> omega) hn]
  refine sum_cast_sub _ _ _ _ _ fun j hj => ?_
  have h2 := digit_cast hR (List.mem_range.1 hj)
  cases H j
  · simp
  · by_cases h3 : 0 ≤ R j
    · simp [h3, h2]
    · simp [h3]; omega

theorem sumNeg_eq (hb : b < W) (hR : ∀ j < n, (R j).natAbs < 2 ^ b)
    (hn : n * 2 ^ (b + 1) < 2 ^ W - 1) (L : Nat → Bool) :
    sumNegOf W b (num W (fun _ => 1) n) (2 ^ (W * n) - 1) (num W (digit b R) n) (mask W n L) =
      ((List.range n).map fun j => if L j then min (R j) 0 else 0).sum := by
  have hW : 0 < W := by omega
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have hd := digit_ltW hb hR
  have hB : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
  have e1 : (2 ^ (W * n) - 1) ^^^ mask W n (fun j => decide (0 ≤ R j)) =
      mask W n (fun j => !decide (0 ≤ R j)) := by
    rw [← num_full]; unfold mask
    rw [num_xor hW (fun _ _ => by omega) fun j _ => mask_lt W _]
    exact num_congr fun j _ => by by_cases h : 0 ≤ R j <;> simp [h]
  have e2 : num W (fun _ => 1) n ^^^ num W (fun j => if decide (0 ≤ R j) then 1 else 0) n =
      num W (fun j => if decide (0 ≤ R j) then 0 else 1) n := by
    rw [num_xor hW (fun _ _ => h1) fun j _ => by split <;> omega]
    exact num_congr fun j _ => by by_cases h : 0 ≤ R j <;> simp [h]
  unfold sumNegOf
  rw [pos_eq hb hR, mpos_eq, e1, e2, num_and_mask hW hd,
    num_and_mask hW (fun j hj => by have := hd j hj; split <;> omega),
    num_and_mask hW (fun j _ => by split <;> omega),
    num_mod_eq (a := 2 ^ (b + 1)) (fun j hj => by have := digit_lt hR hj; split_ifs <;> omega) hn,
    num_mod_eq (a := 2 ^ (b + 1)) (fun j _ => by split_ifs <;> omega) hn]
  refine sum_cast_sub _ _ _ _ _ fun j hj => ?_
  have h2 := digit_cast hR (List.mem_range.1 hj)
  cases L j
  · simp
  · by_cases h3 : 0 ≤ R j
    · simp [h3]
    · simp [h3, h2]; omega

/-- 検査器の `g` は、桁 `R_j + 2^b` を並べた整数である。 -/
theorem g_eq (hR : ∀ j < n, (R j).natAbs < 2 ^ b) :
    (((List.range n).map fun j => R j * pow2 (W * j)).sum +
      ((2 ^ b * num W (fun _ => 1) n : Nat) : Int)).toNat = num W (digit b R) n := by
  have h : ((num W (digit b R) n : Nat) : Int) =
      ((List.range n).map fun j => R j * pow2 (W * j)).sum +
        ((2 ^ b * num W (fun _ => 1) n : Nat) : Int) := by
    rw [num_cast, Nat.mul_comm, num_mul, num_cast, ← sum_map_add']
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [digit_cast hR (List.mem_range.1 hj), Nat.one_mul]; ring
  rw [← h]; simp

end Digits

/-! ### 行の和 -/

theorem pack_eq (W : Nat) (l : List (Nat × Int)) : pack W l = ev (fun j => pow2 (W * j)) l := by
  have h : ∀ (l : List (Nat × Int)) (a : Int),
      l.foldl (fun acc p => acc + p.2 * pow2 (W * p.1)) a = a + ev (fun j => pow2 (W * j)) l := by
    intro l
    induction l with
    | nil => intro a; simp [ev]
    | cons p l ih => intro a; rw [List.foldl_cons, ih, ev_cons]; ring
  unfold pack; rw [h]; simp

/-- `combine` が返す値。`full` は行の並び全体、`prs` はその `i` 番目以降。 -/
theorem combine_spec (full : List (Int × Int)) : ∀ (prs : List (Int × Int)) (ys : List (Nat × Nat))
    (i : Nat) (s rb : Int) (sy : Nat) (s' rb' : Int) (sy' : Nat), full.drop i = prs →
    combine ys prs i s rb sy = some (s', rb', sy') →
    s' = s + (ys.map fun p => (p.2 : Int) * (full.getD p.1 (0, 0)).1).sum ∧
    rb' = rb + (ys.map fun p => (p.2 : Int) * (full.getD p.1 (0, 0)).2).sum ∧
    sy' = sy + (ys.map fun p => p.2).sum := by
  intro prs
  induction prs with
  | nil =>
    intro ys i s rb sy s' rb' sy' _ h
    cases ys with
    | nil => simp [combine] at h; simp [h]
    | cons y ys => simp [combine] at h
  | cons q prs ih =>
    intro ys i s rb sy s' rb' sy' hd h
    cases ys with
    | nil => simp [combine] at h; simp [h]
    | cons y ys =>
      obtain ⟨k, y⟩ := y
      obtain ⟨p, b⟩ := q
      have hd' : full.drop (i + 1) = prs := by
        rw [← List.drop_drop, hd]; rfl
      have hi : full.getD i (0, 0) = (p, b) := by
        have : full[i]? = some (p, b) := by
          rw [← List.head?_drop, hd]; rfl
        rw [List.getD_eq_getElem?_getD, this]; rfl
      rw [combine] at h
      split_ifs at h with h1 h2
      · subst h1
        obtain ⟨e1, e2, e3⟩ := ih _ _ _ _ _ _ _ _ hd' h
        simp only [List.map_cons, List.sum_cons, hi]
        exact ⟨by rw [e1]; ring, by rw [e2]; ring, by rw [e3]; ring⟩
      · exact ih _ _ _ _ _ _ _ _ hd' h

/-- 双対の係数による行の和の、値 `z` での値。 -/
theorem dual_comb_eq (z : Nat → Int) (n : Nat) (rs : List Row)
    (hv : ∀ r ∈ rs, ∀ p ∈ r.1, p.1 < n) (ys : List (Nat × Nat)) :
    (ys.map fun p => (p.2 : Int) * ev z (rowAt rs p.1).1).sum =
      ((List.range n).map fun j => dualCoef rs ys j * z j).sum := by
  induction ys with
  | nil => simp [dualCoef]
  | cons p ys ih =>
    have hrow : ∀ q ∈ (rowAt rs p.1).1, q.1 < n := by
      rcases rowAt_mem rs p.1 with hm | h0
      · exact hv _ hm
      · rw [h0]; simp
    have h1 : (fun j => dualCoef rs (p :: ys) j * z j) =
        fun j => (p.2 : Int) * (coef (rowAt rs p.1).1 j * z j) + dualCoef rs ys j * z j := by
      funext j; simp only [dualCoef, List.map_cons, List.sum_cons]; ring
    rw [h1, sum_map_add', sum_map_mul', ← ev_eq_coef z n _ hrow, ← ih]
    simp

/-! ### 係数の大きさ -/

theorem le_foldl_max (l : List Nat) : ∀ a, a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a b)
    rw [List.foldl_cons]
    refine ⟨(le_max_left a b).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right a x).trans h1
    · exact h2 x hx

theorem coef_zero {l : List (Nat × Int)} {j : Nat} (h : j ∉ l.map Prod.fst) : coef l j = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have h1 := ih h.2
    simp only [coef, List.map_cons, List.sum_cons] at h1 ⊢
    rw [h1, ite_eq_right (Ne.symm h.1)]; rfl

theorem coef_abs {l : List (Nat × Int)} {A : Nat} (hl : (l.map Prod.fst).Nodup)
    (h : ∀ p ∈ l, p.2.natAbs ≤ A) (j : Nat) : (coef l j).natAbs ≤ A := by
  induction l with
  | nil => simp [coef]
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    have h1 := ih hl.2 fun q hq => h q (by simp [hq])
    have h2 : coef (p :: l) j = (if p.1 = j then p.2 else 0) + coef l j := by simp [coef]
    rw [h2]
    split_ifs with hj
    · subst hj
      rw [coef_zero hl.1]; simpa using h p (by simp)
    · simpa using h1

theorem dualCoef_abs {rs : List Row} {A : Nat} (hl : ∀ r ∈ rs, (r.1.map Prod.fst).Nodup)
    (h : ∀ r ∈ rs, ∀ p ∈ r.1, p.2.natAbs ≤ A) (ys : List (Nat × Nat)) (j : Nat) :
    (dualCoef rs ys j).natAbs ≤ (ys.map fun p => p.2).sum * A := by
  induction ys with
  | nil => simp [dualCoef]
  | cons p ys ih =>
    have h1 : (coef (rowAt rs p.1).1 j).natAbs ≤ A := by
      rcases rowAt_mem rs p.1 with hm | h0
      · exact coef_abs (hl _ hm) (h _ hm) j
      · rw [h0]; simp [coef]
    have h2 : dualCoef rs (p :: ys) j =
        (p.2 : Int) * coef (rowAt rs p.1).1 j + dualCoef rs ys j := by simp [dualCoef]
    have h3 := Nat.mul_le_mul_left p.2 h1
    rw [h2, List.map_cons, List.sum_cons, Nat.add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact h3

section Leaf
variable {N : Net} {r : Route}

/-- どの行でも、同じ変数の番号は一度しか現れない。 -/
theorem rows_nodup (hg : groupsOk N = true) {cuts : List Cut}
    (hc : cuts.all (cutOk N) = true) : ∀ row ∈ rows N cuts, (row.1.map Prod.fst).Nodup := by
  have hg' : ∀ g ∈ N.disj ++ N.excl, (g.1 ++ g.2).Nodup := fun g hm =>
    of_decide_eq_true (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hg g hm)).2
  have hfst : ∀ (l : List Nat) (a : Int), (l.map fun i => (i, a)).map Prod.fst = l := by
    intro l a; rw [List.map_map]; exact List.map_id' l
  have hdeg : ∀ v < N.nV, ((degRow N v).1.map Prod.fst).Nodup := by
    intro v hv
    simp only [degRow, List.map_append, hfst, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨List.nodup_range.filter _, ?_, ?_⟩
    · simp [Net.ip, Net.iq, Net.id]; omega
    · intro a ha b hb
      have := mem_incident_lt ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, Net.ip, Net.iq, Net.id] at hb
      omega
  intro row hrow
  simp only [rows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range] at hrow
  rcases hrow with ((((⟨v, hv, hr⟩ | ⟨i, hi, hr⟩) | (rfl | rfl)) | ⟨g, hd, rfl⟩) | ⟨g, hd, rfl⟩) |
    ⟨c, hcm, rfl⟩
  · simp only [vertexRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hdeg v hv
    · have := hdeg v hv
      simp only [negRow, List.map_map]
      exact this
    · simp [Net.ip, Net.iq]; omega
    · simp [Net.ip, Net.id]; omega
  · simp only [edgeRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Net.ip] <;> omega
  · simp only [endsRow, List.map_append, List.map_map]
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · exact List.nodup_range.map fun a b h => by simp [Net.iq] at h; exact h
    · exact List.nodup_range.map fun a b h => by simp [Net.id] at h; exact h
    · intro a ha b hb
      simp only [List.mem_map, List.mem_range, Function.comp, Net.iq, Net.id] at ha hb
      omega
  · simp only [dsumRow, List.map_map]
    exact List.nodup_range.map fun a b h => by simp [Net.id] at h; exact h
  · simp only [disjRow, List.map_append, hfst]
    exact hg' g (List.mem_append_left _ hd)
  · simp only [exclRow, List.map_append, hfst]
    exact hg' g (List.mem_append_right _ hd)
  · have h1 := List.all_eq_true.1 hc c hcm
    simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    have hne : c.u ≠ c.w := by
      intro h; rw [h] at h1; exact absurd (h1.1.2.symm.trans h1.2) (by decide)
    simp only [cutRow, List.map_append, hfst, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨List.nodup_range.filter _, ?_, ?_⟩
    · simp [Net.ip, hne]
    · intro a ha b hb
      have := List.mem_range.1 (List.mem_filter.1 ha).1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Net.ip] at hb
      omega

theorem cost_abs (c : Cert) (j : Nat) : (N.cost j).natAbs ≤ (mkCtx N c).cmax := by
  unfold Net.cost
  split_ifs with h
  · have h' : j < N.edges.length := h
    refine (le_foldl_max (N.edges.map (·.w)) 0).2 _ (List.mem_map.2 ⟨N.edge j, ?_, rfl⟩)
    unfold Net.edge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h']
    exact List.getElem_mem h'
  · simp

theorem amax_le (c : Cert) : ∀ row ∈ rows N c.cuts, ∀ p ∈ row.1,
    p.2.natAbs ≤ (mkCtx N c).amax := by
  intro row hrow p hp
  exact ((le_foldl_max (row.1.map fun p => p.2.natAbs) 0).2 _ (List.mem_map.2 ⟨p, hp, rfl⟩)).trans
    ((le_foldl_max _ 0).2 _ (List.mem_map_of_mem
      (f := fun r : Row => (r.1.map fun p => p.2.natAbs).foldl max 0) hrow))

/-- `D c` を詰めた整数。 -/
theorem pc_eq (c : Cert) : (mkCtx N c).pc =
    ((List.range N.nVar).map fun j => ((c.D : Int) * N.cost j) * pow2 (c.W * j)).sum := by
  have h0 : ((List.range (3 * N.nV)).map (N.nE + ·)).map
      (fun j => ((c.D : Int) * N.cost j) * pow2 (c.W * j)) =
      (List.range (3 * N.nV)).map fun _ => (0 : Int) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => by simp [Net.cost]
  have hz : ((List.range (3 * N.nV)).map fun _ => (0 : Int)).sum = 0 := by simp
  rw [Net.nVar, List.range_add, List.map_append, List.sum_append, h0, hz, add_zero]
  change pack c.W ((List.range N.nE).map fun j => (j, ((c.D * (N.edge j).w : Nat) : Int))) = _
  rw [pack_eq, ev, List.map_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  simp [Net.cost, List.mem_range.1 hj]

/-- 葉の検査に通れば、`leaf_bound` の上界は `D * T` より小さい。 -/
theorem checkLeaf_bound (hN : N.WellFormed) (c : Cert) (hK : c.K + 1 ≤ c.W)
    (hn : N.nVar * 2 ^ (c.W - c.K) < 2 ^ c.W - 1) (hg : groupsOk N = true)
    (hc : c.cuts.all (cutOk N) = true) (H L : Nat → Bool) (ys : List (Nat × Nat))
    (h : checkLeaf (mkCtx N c) (mask c.W N.nVar H) (mask c.W N.nVar L) ys = true) :
    dualRhs (rows N c.cuts) ys +
        ((List.range N.nVar).map fun j =>
          if H j then max (resid c.D N.cost (rows N c.cuts) ys j) 0 else 0).sum +
        ((List.range N.nVar).map fun j =>
          if L j then min (resid c.D N.cost (rows N c.cuts) ys j) 0 else 0).sum <
      (c.D : Int) * c.T := by
  obtain ⟨b, hb⟩ : ∃ b, c.W - c.K = b + 1 := ⟨c.W - c.K - 1, by omega⟩
  have hbW : b < c.W := by omega
  have hb' : c.W - c.K - 1 = b := by omega
  rw [hb] at hn
  unfold checkLeaf at h
  split at h
  · simp at h
  rename_i s rb sy hcomb
  have h2 := Bool.and_eq_true_iff.1 h
  have h3 : sy * (mkCtx N c).amax + c.D * (mkCtx N c).cmax < 2 ^ (c.W - c.K - 1) :=
    of_decide_eq_true h2.1
  have h4 : rb + sumPosOf c.W (c.W - c.K - 1) (rep c.W N.nVar)
        ((mkCtx N c).pc - s + ((2 ^ (c.W - c.K - 1) * rep c.W N.nVar : Nat) : Int)).toNat
        (mask c.W N.nVar H) +
      sumNegOf c.W (c.W - c.K - 1) (rep c.W N.nVar) (2 ^ (c.W * N.nVar) - 1)
        ((mkCtx N c).pc - s + ((2 ^ (c.W - c.K - 1) * rep c.W N.nVar : Nat) : Int)).toNat
        (mask c.W N.nVar L) < (c.D : Int) * c.T := of_decide_eq_true h2.2
  rw [hb', rep_eq (by omega)] at h4
  rw [hb'] at h3
  -- `combine` の結果
  set rs := rows N c.cuts with hrs
  have hget : ∀ k, (rs.map fun r : Row => (pack c.W r.1, r.2)).getD k (0, 0) =
      (pack c.W (rowAt rs k).1, (rowAt rs k).2) := by
    intro k
    unfold rowAt
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rs[k]? <;> simp [pack]
  obtain ⟨e1, e2, e3⟩ := combine_spec
    (rs.map fun r : Row => (pack c.W r.1, r.2)) (mkCtx N c).prs ys 0 0 0 0
    s rb sy rfl hcomb
  simp only [hget, zero_add] at e1 e2 e3
  simp only [pack_eq] at e1
  rw [dual_comb_eq _ N.nVar rs (rows_lt hN hg hc)] at e1
  have hrb : rb = dualRhs rs ys := e2
  -- 残りの係数の大きさ
  have hR : ∀ j < N.nVar, (resid c.D N.cost rs ys j).natAbs < 2 ^ b := by
    intro j _
    have a1 : (dualCoef rs ys j).natAbs ≤ _ := dualCoef_abs (rows_nodup hg hc) (amax_le c) ys j
    have a2 := Nat.mul_le_mul_left c.D (cost_abs (N := N) c j)
    rw [← e3] at a1
    have a3 : ((c.D : Int) * N.cost j).natAbs = c.D * (N.cost j).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have a4 := Int.natAbs_sub_le ((c.D : Int) * N.cost j) (dualCoef rs ys j)
    unfold resid
    omega
  have hs : (mkCtx N c).pc - s =
      ((List.range N.nVar).map fun j => resid c.D N.cost rs ys j * pow2 (c.W * j)).sum := by
    have a1 : (fun j => ((c.D : Int) * N.cost j) * pow2 (c.W * j)) =
        fun j => resid c.D N.cost rs ys j * pow2 (c.W * j) +
          dualCoef rs ys j * pow2 (c.W * j) := by
      funext j; unfold resid; ring
    rw [pc_eq, e1, a1, sum_map_add']; ring
  rw [hs, g_eq hR, sumPos_eq hbW hR hn, sumNeg_eq hbW hR hn, hrb] at h4
  exact h4

/-- 葉の検査に通れば、葉の条件（上限 `H`、下限 `L`）に合う有効な経路の長さは `T` より小さい。 -/
theorem checkLeaf_sound (hN : N.WellFormed) (c : Cert) (hK : c.K + 1 ≤ c.W)
    (hn : N.nVar * 2 ^ (c.W - c.K) < 2 ^ c.W - 1) (hg : groupsOk N = true)
    (hc : c.cuts.all (cutOk N) = true) (h : Valid N r) (H L : Nat → Bool)
    (hH : ∀ j < N.nVar, H j = false → vec N r j = 0)
    (hL : ∀ j < N.nVar, L j = true → vec N r j = 1) (ys : List (Nat × Nat))
    (hcheck : checkLeaf (mkCtx N c) (mask c.W N.nVar H) (mask c.W N.nVar L) ys = true) :
    r.length N < c.T := by
  have h1 := leaf_bound hN hg h hc c.D H L hH hL ys
  have h2 := checkLeaf_bound hN c hK hn hg hc H L ys hcheck
  have h3 : (c.D : Int) * r.length N < (c.D : Int) * c.T := h1.trans_lt h2
  exact_mod_cast lt_of_mul_lt_mul_left h3 (Int.natCast_nonneg _)

end Leaf

end LongestTicket
