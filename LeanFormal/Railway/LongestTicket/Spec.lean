/-
# 最長片道切符：仕様（定義だけ）

路線網を重み付きの多重グラフとして表し、片道乗車券として有効な経路と、その長さを定める。
主定理は、このファイルの定義と、検査器が証明書を受け入れたことだけを使って述べる。

長さは営業キロ（0.1 km 単位の自然数）で測る。対象は JR 鉄道線（データ側で選ぶ）。
規則の個別の特例（経路特定区間、新幹線と在来線の扱いなど）は、データに付いた
「選言制約」「排他制約」として与える（先行研究 nue-of-k/lop の入力形式と同じ意味）。
-/

namespace LongestTicket

/-- 枝（駅間の線区）。両端の駅の番号と、営業キロ（0.1 km 単位）。 -/
structure Edge where
  u : Nat
  v : Nat
  w : Nat
  deriving Repr, DecidableEq

/-- 路線網。駅は `0, 1, …, nV - 1`、枝は `edges` の位置で番号を付ける。

* `disj`：選言制約の組 `(P, M)`。「P の枝を少なくとも 1 本使う」か
  「M の枝のうち少なくとも 1 本を使わない」かのどちらかが成り立たなければならない。
* `excl`：排他制約の組 `(S, C)`。S の枝は高々 1 本しか使えず、
  S の枝を 1 本でも使うなら C の枝は 1 本も使えない。 -/
structure Net where
  nV : Nat
  edges : List Edge
  disj : List (List Nat × List Nat)
  excl : List (List Nat × List Nat)
  deriving Repr

/-- 番号 `i` の枝（範囲外なら重み 0 の仮の枝）。 -/
def Net.edge (N : Net) (i : Nat) : Edge := N.edges.getD i ⟨0, 0, 0⟩

/-- 枝 `e` が駅 `a` と駅 `b` を結ぶ（向きは問わない）。 -/
def Joins (e : Edge) (a b : Nat) : Prop := (e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a)

/-- 経路：駅の列 `v₀, v₁, …, v_k` と枝の列 `e₁, …, e_k`。 -/
structure Route where
  verts : List Nat
  edges : List Nat
  deriving Repr, DecidableEq

/-- 片道乗車券として有効な経路。

1. 枝は 1 本以上で、駅の列は枝の列より 1 つ長い。
2. 各枝 `eᵢ` は路線網の枝で、駅 `v_{i-1}` と `vᵢ` を結ぶ。
3. 同じ枝を二度使わない。
4. 最後の駅 `v_k` を除いて、同じ駅を二度通らない。
   （最後の駅だけは、すでに通った駅に戻ってよい。始発駅に戻れば環状、
   途中の駅に戻れば P の字。戻った時点で経路は終わる。）
5. 選言制約と排他制約を満たす。 -/
structure Valid (N : Net) (r : Route) : Prop where
  nonempty : r.edges ≠ []
  length_verts : r.verts.length = r.edges.length + 1
  edges_lt : ∀ e ∈ r.edges, e < N.edges.length
  joins : ∀ i < r.edges.length,
    Joins (N.edge (r.edges.getD i 0)) (r.verts.getD i 0) (r.verts.getD (i + 1) 0)
  edges_nodup : r.edges.Nodup
  verts_nodup : r.verts.dropLast.Nodup
  disj : ∀ g ∈ N.disj, (∃ e ∈ g.1, e ∈ r.edges) ∨ (∃ e ∈ g.2, e ∉ r.edges)
  excl : ∀ g ∈ N.excl,
    (g.1.filter (· ∈ r.edges)).length ≤ 1 ∧ ((∃ e ∈ g.1, e ∈ r.edges) → ∀ e ∈ g.2, e ∉ r.edges)

/-- 経路の長さ（営業キロの合計、0.1 km 単位）。 -/
def Route.length (N : Net) (r : Route) : Nat := (r.edges.map fun i => (N.edge i).w).sum

/-- 路線網が整っている：各枝の両端は駅の番号の範囲内で、両端は異なる。
制約に現れる枝の番号が範囲内にあることは、ここには含めず、検査器が確かめる（`Check.lean` の `groupsOk`）。 -/
structure Net.WellFormed (N : Net) : Prop where
  ends_lt : ∀ e ∈ N.edges, e.u < N.nV ∧ e.v < N.nV
  no_loop : ∀ e ∈ N.edges, e.u ≠ e.v

end LongestTicket
