# longest-ticket-compute

このリポジトリは、JR の最長片道切符の経路を求め、それより長い有効な経路がないことの証明書を作るための計算用である。
証明書は、定理証明支援系 Lean で書いた検査器で確かめる。
検査器は `LeanFormal/Railway/LongestTicket/` に置いている。構想のメモと、証明書を Lean の形式に書き出したファイルは、非公開のリポジトリ lean-formal に置いている。

## ファイルの構成

- `data/nue-lop/` には、鵺氏の nue-of-k/lop の入力ファイル（TSV）を置いている。取り込んだ commit は `SOURCE_COMMIT` に、出典と変更点は `data/nue-lop/README.md` に書いた。このデータは中間素材であり、完成版では JR などの公的なデータから路線網を構成し直す。
- `compute/lopdata.py` は、TSV を読み、グラフと規則の制約を作る。距離は営業キロで測り、JR の鉄道線だけを対象とし、規則の解釈はファイルの既定に従う。
- `compute/route.py` は、経路が有効な片道経路かどうかを判定する。定義は Lean の仕様と同じである。
- `compute/bnb.py` は、分枝限定法で最長経路を探す。あわせて、線形計画の双対から上界の証明書（JSON）を作り、Python の整数演算で検査する。
- `compute/ilp.py` は、PuLP と CBC で同じ問題を別に解く。結果の照合に使う。
- `compute/export_lean.py` は、証明書を Lean のデータファイルに書き出す。
- `compute/check_certs.py` は、`certs/` の証明書をすべて Python の整数演算で検査し、記録した経路が最長であることを Lean の定理として述べるファイルを書き出す。GitHub Actions は、この2つの検査を毎回行う。
- `LeanFormal/Railway/LongestTicket/Spec.lean` は、路線網、有効な経路、経路の長さを定義する。
- `LeanFormal/Railway/LongestTicket/Check.lean` は、制約の行を作り、証明書を検査する。
- `LeanFormal/Railway/LongestTicket/Sound.lean` は、検査器の正しさの証明のうち、有効な経路が制約の行を満たすことと、双対による上界を収める。
- `LeanFormal/Railway/LongestTicket/Packed.lean` は、検査器が大きな整数に詰めて行う計算が、その上界に一致することを証明する。
- `LeanFormal/Railway/LongestTicket/Main.lean` は、検査に通れば本当に最長であること（主定理）を証明する。
- `certs/` には、四国、北海道、九州の証明書（JSON）を置いている。

```powershell
python compute/bnb.py shikoku -o out/cert_shikoku.json
```

## 先行研究と関連する取り組み

最長片道切符の厳密な最長経路は、整数計画法によって求められている。
このリポジトリの定式化は自前で書いたものだが、問題の捉え方とデータは、次の先行研究に負っている。

- 葛西隆也・宮代隆平「最長片道きっぷ ―理論と実践―」、第42回プログラミング・シンポジウム報告集、pp. 51–62、2001年。次の2004年の解説より前に出た、同じ著者による報告である。
- 宮代隆平・葛西隆也「最長片道切符」、オペレーションズ・リサーチ 49(1)、2004年。整数計画法で厳密な最長経路を求めた。経路の形を3種類（一本の線、輪、輪と線のつながったもの）に分けている。
- 葛西隆也（SWA）氏の計算道具を、葛西氏の許諾のもとで改修したものが、yonezawaizumi/lop-toolkit として公開されている。
- 鵺氏は、規則の解釈ごとの最長経路の比較と、整数計画法のソルバー（nue-of-k/lop）を公開している（「総合雑学 鵺帝国」https://nue2004.info/railway/lop/ ）。このリポジトリの入力データは、このソルバーのものである。
- J. Kawahara, T. Saitoh, H. Suzuki, R. Yoshinaka, "Solving the Longest Oneway-Ticket Problem and Enumerating Letter Graphs by Augmenting the Two Representative Approaches with ZDDs", Computational Intelligence in Information Systems (CIIS 2016), Advances in Intelligent Systems and Computing 532, pp. 294–305, 2016. 二分決定図の一種（ZDD）を使う別の手法である。

整数計画の最適性を、独立の検査器で確かめられる証明書で示す考え方は、K. K. H. Cheung, A. Gleixner, D. E. Steffy, "Verifying Integer Programming Results", IPCO 2017, LNCS 10328, pp. 148–160 にある。
このリポジトリの証明書も、同じ考え方に立つ。

この論文の証明書の形式（VIPR）については、検査の正しさを形式的に証明した取り組みがある。

- cruisesong7/LeanVIPR は、VIPR の証明書の検査器を Lean 4 で書き、その正しさを証明している。整数計画の問題一般を対象とする。
- JonadPulaj/vipr-gator は、VIPR の証明書の検査規則を、検証用の道具 Why3 で形式化している。

このリポジトリの検査器は、最長片道切符に専用のものである。路線網と経路の規則から整数計画の制約を作る部分も、Lean で書いている。

2026年12月25日に、次の範囲で関連する取り組みを調べた。

- 論文は、CiNii Research、J-STAGE、Crossref、OpenAlex、arXiv を検索した。「最長片道切符」「longest oneway ticket」のほか、整数計画の証明書の検証に関する語を使った。
- GitHub は、リポジトリ、Lean のコード、Issue と Pull Request を検索した。LeanVIPR と vipr-gator は、取得して中身を確かめた。
- ウェブは、日本語と英語で検索した。

最長経路を求めるプログラムは、上のほかにも GitHub に複数ある。
この範囲では、最長片道切符が最長であることを Lean や Coq などの定理証明支援系で検証した取り組みは見つからなかった。

## 作成の過程と確認の状況

このリポジトリは、リポジトリの所有者である gamishi の指示のもとで、AI（Anthropic の Claude Code）が作った。

- **gamishi が決めたこと**：次の事項は、gamishi が決めた。
  - 題材を選んだこと。
  - 目標を「最長であることの機械検証と、規則の形式的な仕様」に絞ったこと。
  - 入力データに nue-of-k/lop を中間素材として使い、完成版では公的なデータから構成し直すこと。
  - データを公開してよいこと。
  - 計算を公開の CI で行うこと。
- **AI が書いたもの**：次のものは、すべて AI が書いた。
  - 先行研究の調査。
  - 定式化（線形計画の行の設計）。
  - Python のコード。
  - 証明書の生成。
  - Lean の仕様と検査器、その正しさの証明。
  - この README。
- **確認の状況**：
  - 証明書は、Python の整数演算と Lean の検査器の両方で確かめた。どちらも計算機による確認である。
  - 検査器が正しいこと（検査に通れば本当に最長であること）は、Lean で証明した（`Main.lean` の `isLongest_of_check`）。使っている公理は、Lean の標準の3つ（`propext`、`Classical.choice`、`Quot.sound`）だけである。
  - 四国 672.9 km、北海道 1,545.9 km、九州 1,321.8 km の経路は、それぞれの地域の路線網で最長であることを、この定理から導いた。成り立つのは、`Spec.lean` の定義と、`data/nue-lop/` のデータから作った路線網についてである。定義が規則の条文に合っていることと、データが実際の路線網に合っていることは、この証明の対象ではない。
  - gamishi による確認は、上に挙げた方針の判断である。コードと計算結果の確認は、計算機による。

## 保証

このリポジトリのコードとデータは無保証である。計算結果は、Lean の検査器で確かめることを前提に扱う。

## ライセンス

`data/nue-lop/` を除き、Apache License 2.0 で公開する（`LICENSE` を参照）。
`data/nue-lop/` のファイルは、鵺氏の nue-of-k/lop から取り込んだものである。このフォルダはこのライセンスの対象外であり、権利は元の作者にある。
