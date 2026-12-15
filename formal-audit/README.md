# 3D Ising 解文献 · 形式化验证工作区

日期：2026-12-14　状态：初始化

本目录用于对“可检索到的、关于三维 Ising 模型解的文章”做三级分类，并逐篇进行形式化（Lean 4.8.0）验证或证伪。

## 目录

```
3d-ising-formal-audit/
├── README.md              本文件：目标、约定、工具链
├── TIERS.md               三级分类标准与每级对应的形式化方式
├── corpus.csv             文献清单：分级、状态、形式化级别、已有机器产物
├── tierA_claimed_solutions/   甲类：声称精确解（核查对象）
├── tierB_rigorous_results/    乙类：严格结果
├── tierC_numerical_methods/   丙类：数值/方法/背景
├── lean/                  Lean 4 形式化工作区（按 arXiv 号分目录）
└── logs/                  编译与验证日志
```

## 三级分类

| 级 | 含义 | 形式化方式 |
|---|---|---|
| **甲** | 声称给出 3D Ising 的精确解（含“α 值精确”“配分函数闭式”“临界指数闭式”等） | 逐字写出核心声称 + 其假设，再用已知机证事实（bootstrap 严格界、已算高低温系数、内部恒等式）证伪或定位缺口 |
| **乙** | 严格结果（成立或不成立可判定，含形式化证书） | 有 Lean/证书的复建核对；无产物的做陈述级形式化 + 关键引理 |
| **丙** | 数值/CFT/方法/背景 | 不做证明形式化；仅登记数据与引用区间 |

## 形式化级别（每一级内部的分级）

- **A0 / B0**：可直接运行并由 Lean 核验（已有或可即写）
- **A1 / B1**：核心为有限代数/组合恒等式，可写成 Lean，工作量可控
- **A2 / B2**：需要多步推导或数值/区间算术，需拆成引理逐个形式化
- **A3 / B3**：依赖未形式化的大件（概率极限、RG、bootstrap 证书体系等），仅能做到陈述级/假设级

## 工具链（本机实测）

- Lean：`lean` 4.8.0（commit `df668f00e6c0`，可通过 `$env:LEAN_EXE` 指定，默认回退 `%TEMP%\IsingLean480\lean-4.8.0-windows\bin\lean.exe` 或 `PATH` 中的 `lean`）
- Mathlib：Mathlib 4.8.0（可通过 `$env:MATHLIB4_DIR` 指定，默认 `%TEMP%\ising-mathlib4-v4.8.0`；按模块导入可用）
- 依赖 olean：`.lake/packages/{aesop,batteries,importGraph,proofwidgets,Qq}/.lake/build/lib`
- 没有 `lake.exe` / `elan`：直接调 `lean.exe`，用 `LEAN_PATH` 指定模块路径。

调用模板见 `lean/README.md`。

## 工作流程（逐篇）

1. 在 `corpus.csv` 选一条甲类/乙类；
2. `lean/<arXiv号>/README.md` 记录：论文标题、核心定理原文、形式化计划；
3. 写 `lean/<arXiv号>/*.lean`：先陈述（`theorem ... := by sorry` 也可先建壳），再补证明；
4. 跑 `lean.exe`，把输出与公理报告存入 `logs/`；
5. 更新 `corpus.csv` 的 `status` 列：`待处理 → 已提取 → 已形式化 / 已证伪 / 仅陈述`。

## 边界

- 本工作区只做“推导/声称”的形式化与证伪，不重算物理数值。
- 任何“已证伪”条目都必须附 Lean 文件 + 可复现日志；仅有纸面论证的标为“纸面”。

## 当前语料（2026-12-14 已分类）

- 来源：arXiv API `abs:"Ising" AND abs:"three-dimensional"` 全量 914 条，另加 16 条定点补充（2612.02396、2610.20701、2611.16943、2611.31872、2611.37518、2610.17797 等），去重后 **924 条**。
- 结果：**甲 18 / 乙 47 / 丙 859**。
- 文件：`corpus_raw.json`（914 条原始）、`corpus_supplement.json`（16 条）、`corpus_classified.json`（924 条带分级）、`corpus_all.csv`、`corpus_summary.md`、各 `tier*/list_*.csv`。
- 分类脚本：`fetch_corpus.py`、`fetch_supplement.py`、`classify2.py`（可重跑）。
- `corpus_all.csv` 的 `method` 列：`curated` = 人工确认，`rule` = 关键词初筛；`flags` 列标了 `2D`/`quantum`/`quasi-lowD`。

**注意**：乙类中 `rule` 命中的条目只是“严格信号”初筛，可能混入综述或非严格论文；进入形式化前需逐条复核。甲类已逐条人工过一遍。

## PDF 下载（2026-12-15 02:58 完成）

- 共存 **922 篇 PDF**：甲 18、乙 47、丙 857，合计约 1.26 GB，分别在 `tier*/pdf/`。
- 2 篇 arXiv 侧无 PDF（`1001.3023v3`、`hep-lat/9312049v1`，`arxiv.org/pdf/...` 返回 404），已把 arXiv API 元数据存成 `tier*/pdf/_NO_PDF_*.txt` 占位。
- 下载清单：`pdf_manifest.jsonl`（含 arxiv、tier、path、size、sha256、status、time）；`status` 取值 `ok` / `fail` / `no-pdf-404`。
- 下载脚本：`download_pdf.py`（首轮顺序）、`download_pdf2.py`（续传/并发，最终单线程 10 s 间隔）。过程中触发过 arXiv 429（3 并发），已退避并改为单线程；最终缺的 7 篇中 5 篇补成功，2 篇为无 PDF。
- 下载后校验：922 篇均以 `%PDF` 开头、大小 > 10 KB；与 `corpus_classified.json` 的 924 条比对，缺失仅上述 2 篇。

**形式化已开始**：甲类第一篇 `2610.17797`（Liivand）的原文文本与形式化计划见 `lean/2610.17797/README.md`。
