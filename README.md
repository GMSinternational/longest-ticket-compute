# longest-ticket-compute（非公開）

JR の最長片道切符の経路を求め、「それより長い有効な経路はない」ことの証明書を作る計算用リポジトリ。
証明書は lean-formal（`LeanFormal/Railway/LongestTicket/`）の検査器で確かめる。
構想と方針：lean-formal の `docs/最長片道切符_構想.md`。

- `data/nue-lop/`：nue-of-k/lop（commit は `SOURCE_COMMIT`）の入力 TSV。ライセンス表示がないので、
  公開時には差し替えを検討する（ユーザーの方針：まず取れるところから取り、ライセンスは後で調整）。
- `compute/lopdata.py`：TSV を読み、グラフと規則の制約を作る（流儀：営業キロ、JR 鉄道線のみ、ファイルの既定）。
- `compute/route.py`：有効な片道経路の判定（Lean の仕様と同じ定義）。
- `compute/bnb.py`：分枝限定法。最長経路を見つけ、双対による上界の証明書（JSON）を出し、Python の整数演算で検査する。
- `compute/ilp.py`：PuLP + CBC による独立の計算（照合用）。

```powershell
python compute/bnb.py shikoku -o out/cert_shikoku.json
```
