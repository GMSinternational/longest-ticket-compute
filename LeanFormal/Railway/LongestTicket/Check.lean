/-
# 最長片道切符：証明書の検査器（計算できる定義）

線形緩和の行を路線網から作り、分枝限定法の木の各葉で、双対の線形結合による上界が
目標 `T` を下回ることを確かめる。正しさの証明は `Sound.lean` に書く。

変数の番号：枝 `e` の使用 `x_e` は `e`、駅 `v` について `p_v` は `E + v`、
`q_v` は `E + V + v`、`d_v` は `E + 2V + v`（`E` は枝の数、`V` は駅の数）。

計算の工夫：行 `k` の係数ベクトルを、基数 `M = 2^W` の 1 つの整数 `Σ_j a_kj M^j` に詰める。
葉ごとの `R = D c - Σ_k Y_k A_k` は、この整数の線形結合 1 回で求まる。各成分の大きさが
`B = 2^(W-K-1)` 未満であることを確かめたうえで `R + B Σ_j M^j` を作ると、その基数 `M` の
各桁はちょうど `R_j + B` になる。桁ごとの符号はビット `W-K-1` で分かり、上界に要る
「上限 1 の変数の正の成分の和」と「下限 1 の変数の負の成分の和」は、マスクとの論理積と
`M - 1` での剰余（桁の和）で、成分の数によらない回数の整数演算で求まる。
`K` は桁の和があふれないための余白で、`n * 2^(W-K) < M - 1` を確かめる。
-/
import LeanFormal.Railway.LongestTicket.Spec

namespace LongestTicket

/-- 行：係数の並び `(変数の番号, 係数)` と右辺。意味は `Σ a * z j ≤ b`。 -/
abbrev Row := List (Nat × Int) × Int

/-- 連結の行の情報：頂点集合 `S`（ビット列）、`S` の中の駅 `u`、外の駅 `w`。 -/
structure Cut where
  S : Nat
  u : Nat
  w : Nat
  deriving Repr

/-- 分枝限定法の木。葉は双対の係数 `(行の番号, Y)` の並び（行の番号の昇順）。
節は変数 `j` を 0 と 1 に固定する。 -/
inductive Tree where
  | leaf (ys : List (Nat × Nat))
  | node (j : Nat) (zero one : Tree)
  deriving Repr

/-- 証明書：「長さ `T` 以上の有効経路はない」。`D` は双対の倍率、`W` は詰めるときの桁の幅、
`K` は桁の和のための余白のビット数。 -/
structure Cert where
  T : Nat
  D : Nat
  W : Nat
  K : Nat
  cuts : List Cut
  tree : Tree
  deriving Repr

section Rows
variable (N : Net)

def Net.nE : Nat := N.edges.length
def Net.nVar : Nat := N.nE + 3 * N.nV
def Net.ip (v : Nat) : Nat := N.nE + v
def Net.iq (v : Nat) : Nat := N.nE + N.nV + v
def Net.id (v : Nat) : Nat := N.nE + 2 * N.nV + v

/-- 駅 `v` に接する枝の番号。 -/
def Net.incident (v : Nat) : List Nat :=
  ((List.range N.nE).filter fun i => (N.edge i).u == v || (N.edge i).v == v)

/-- 次数の行：`deg(v) - 2 p_v + q_v - d_v ≤ 0`。 -/
def degRow (v : Nat) : Row :=
  ((N.incident v).map (fun i => (i, (1 : Int))) ++
    [(N.ip v, -2), (N.iq v, 1), (N.id v, -1)], 0)

def negRow (r : Row) : Row := (r.1.map fun p => (p.1, -p.2), -r.2)

def vertexRows (v : Nat) : List Row :=
  [degRow N v, negRow (degRow N v), ([(N.iq v, 1), (N.ip v, -1)], 0),
    ([(N.id v, 1), (N.ip v, -1)], 0)]

def edgeRows (i : Nat) : List Row :=
  [([(i, 1), (N.ip (N.edge i).u, -1)], 0), ([(i, 1), (N.ip (N.edge i).v, -1)], 0)]

def endsRow : Row :=
  ((List.range N.nV).map (fun v => (N.iq v, (1 : Int))) ++
    (List.range N.nV).map (fun v => (N.id v, (1 : Int))), 2)

def dsumRow : Row := ((List.range N.nV).map fun v => (N.id v, (1 : Int)), 1)

def disjRow (g : List Nat × List Nat) : Row :=
  (g.1.map (fun i => (i, (-1 : Int))) ++ g.2.map (fun i => (i, (1 : Int))),
    (g.2.length : Int) - 1)

def exclRow (g : List Nat × List Nat) : Row :=
  let big : Nat := max 1 g.2.length
  (g.1.map (fun i => (i, (big : Int))) ++ g.2.map (fun i => (i, (1 : Int))), big)

def cutRow (c : Cut) : Row :=
  (((List.range N.nE).filter fun i => c.S.testBit (N.edge i).u != c.S.testBit (N.edge i).v).map
      (fun i => (i, (-1 : Int))) ++ [(N.ip c.u, 1), (N.ip c.w, 1)], 1)

/-- 線形緩和のすべての行（Python 側の `bnb.Model` と同じ順序）。 -/
def rows (cuts : List Cut) : List Row :=
  ((List.range N.nV).flatMap (vertexRows N)) ++ ((List.range N.nE).flatMap (edgeRows N)) ++
    [endsRow N, dsumRow N] ++ N.disj.map disjRow ++ N.excl.map exclRow ++
    cuts.map (cutRow N)

/-- 目的関数の係数：枝の営業キロ、他は 0。 -/
def Net.cost (j : Nat) : Int := if j < N.nE then (N.edge j).w else 0

end Rows

section Packing

/-- `2^k` を整数として（核で速く計算できる自然数の累乗を使う）。 -/
def pow2 (k : Nat) : Int := ((2 ^ k : Nat) : Int)

/-- 行の係数を基数 `2^W` の整数に詰める。 -/
def pack (W : Nat) (r : List (Nat × Int)) : Int :=
  r.foldl (fun acc p => acc + p.2 * pow2 (W * p.1)) 0

/-- 各桁が 1 の数 `Σ_{j<n} 2^(W j)`。 -/
def rep (W n : Nat) : Nat := (2 ^ (W * n) - 1) / (2 ^ W - 1)

end Packing

section Checker

/-- 葉の検査に使う、木全体で共通の値。 -/
structure Ctx where
  n : Nat
  W : Nat
  K : Nat
  D : Nat
  T : Nat
  amax : Nat
  cmax : Nat
  /-- `D c` を詰めた整数。 -/
  pc : Int
  /-- 各行を詰めた整数と右辺。 -/
  prs : List (Int × Int)
  /-- `Σ_j 2^(W j)`。 -/
  one : Nat
  /-- `2^(W n) - 1`。 -/
  all : Nat

/-- 双対の係数（行の番号の昇順）と行の並びを突き合わせ、`Σ Y_k P_k`、`Σ Y_k b_k`、`Σ Y_k` を求める。
番号が昇順でないか範囲外なら `none`。 -/
def combine : List (Nat × Nat) → List (Int × Int) → Nat → Int → Int → Nat →
    Option (Int × Int × Nat)
  | [], _, _, s, rb, sy => some (s, rb, sy)
  | _ :: _, [], _, _, _, _ => none
  | (k, y) :: ys, (p, b) :: prs, i, s, rb, sy =>
    if k = i then combine ys prs (i + 1) (s + (y : Int) * p) (rb + (y : Int) * b) (sy + y)
    else if i < k then combine ((k, y) :: ys) prs (i + 1) s rb sy
    else none

/-- 葉の検査。`H` は上限が 1 の変数の桁が全部 1 のマスク、`L` は下限が 1 の変数の同様のマスク。 -/
def checkLeaf (c : Ctx) (H L : Nat) (ys : List (Nat × Nat)) : Bool :=
  match combine ys c.prs 0 0 0 0 with
  | none => false
  | some (s, rb, sy) =>
    let b := c.W - c.K - 1
    let B : Nat := 2 ^ b
    let m : Nat := 2 ^ c.W - 1
    -- 桁がちょうど R_j + B になる整数
    let g : Nat := (c.pc - s + ((B * c.one : Nat) : Int)).toNat
    let pos : Nat := (g >>> b) &&& c.one
    let mpos : Nat := pos * m
    let mneg : Nat := c.all ^^^ mpos
    let sumPos : Int := (((g &&& mpos &&& H) % m : Nat) : Int) - ((B * ((pos &&& H) % m) : Nat) : Int)
    let sumNeg : Int :=
      (((g &&& mneg &&& L) % m : Nat) : Int) - ((B * (((c.one ^^^ pos) &&& L) % m) : Nat) : Int)
    decide (sy * c.amax + c.D * c.cmax < B) && decide (rb + sumPos + sumNeg < (c.D : Int) * c.T)

/-- 木の検査。節で変数 `j` を 0 に固定すると `H` の桁 `j` を消し、1 に固定すると `L` の桁 `j` を立てる。 -/
def checkTree (c : Ctx) : Nat → Nat → Tree → Bool
  | H, L, .leaf ys => checkLeaf c H L ys
  | H, L, .node j t0 t1 =>
    let f := (2 ^ c.W - 1) * 2 ^ (c.W * j)
    decide (j < c.n) && checkTree c (H &&& (c.all ^^^ f)) L t0 && checkTree c H (L ||| f) t1

variable (N : Net)

/-- 木全体で共通の値を作る。 -/
def mkCtx (c : Cert) : Ctx :=
  let rs := rows N c.cuts
  let n := N.nVar
  { n, W := c.W, K := c.K, D := c.D, T := c.T
    amax := (rs.map fun r => (r.1.map fun p => p.2.natAbs).foldl max 0).foldl max 0
    cmax := (N.edges.map (·.w)).foldl max 0
    pc := pack c.W ((List.range N.nE).map fun j => (j, ((c.D * (N.edge j).w : Nat) : Int)))
    prs := rs.map fun r => (pack c.W r.1, r.2)
    one := rep c.W n
    all := 2 ^ (c.W * n) - 1 }

/-- 連結の行の情報が正しい：`u` と `w` は駅の番号で、`u` は `S` の中、`w` は `S` の外にある。
番号が範囲外だと、`p_u` のつもりの番号が別の変数を指し、行が正しくなくなる。 -/
def cutOk (k : Cut) : Bool :=
  decide (k.u < N.nV) && decide (k.w < N.nV) && k.S.testBit k.u && !k.S.testBit k.w

/-- 選言制約と排他制約に現れる枝の番号が、すべて範囲内にあり、1つの制約の中で重ならない。
同じ番号が重なると、行の係数が `amax` を超え、詰めた整数の桁があふれることがある。 -/
def groupsOk : Bool :=
  (N.disj ++ N.excl).all fun g =>
    ((g.1 ++ g.2).all fun i => decide (i < N.nE)) && decide (g.1 ++ g.2).Nodup

/-- 証明書全体の検査。 -/
def check (c : Cert) : Bool :=
  let x := mkCtx N c
  decide (c.K + 1 ≤ c.W) && decide (x.n * 2 ^ (c.W - c.K) < 2 ^ c.W - 1) &&
    groupsOk N && c.cuts.all (cutOk N) &&
    checkTree x x.all 0 c.tree

end Checker

end LongestTicket
