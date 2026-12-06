# longest-ticket-compute

JR の最長片道切符の経路を求め、「それより長い有効な経路はない」ことの証明書を作る計算用リポジトリ。
証明書は lean-formal（`LeanFormal/Railway/LongestTicket/`）の検査器で確かめる。
構想と方針：lean-formal の `docs/最長片道切符_構想.md`。

- `data/nue-lop/`：鵺氏の nue-of-k/lop（commit は `SOURCE_COMMIT`）の入力 TSV。出典と変更点は
  `data/nue-lop/README.md`。中間素材であり、完成版では JR などの公的なデータから路線網を構成し直す。
- `compute/lopdata.py`：TSV を読み、グラフと規則の制約を作る（流儀：営業キロ、JR 鉄道線のみ、ファイルの既定）。
- `compute/route.py`：有効な片道経路の判定（Lean の仕様と同じ定義）。
- `compute/bnb.py`：分枝限定法。最長経路を見つけ、双対による上界の証明書（JSON）を出し、Python の整数演算で検査する。
- `compute/ilp.py`：PuLP + CBC による独立の計算（照合用）。

```powershell
python compute/bnb.py shikoku -o out/cert_shikoku.json
```

## 先行研究

最長片道切符を整数計画問題として解く手法は SWA（葛西隆也）氏が確立し、鵺氏が流儀ごとの比較と
ソルバー（nue-of-k/lop）を公開している。このリポジトリの定式化は自前で書いたものだが、
問題の捉え方とデータはこれらの先行研究に負っている。

## 保証

無保証。計算結果は、Lean の検査器で確かめる前提で扱う。
