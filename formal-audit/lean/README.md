# Lean 4 形式化工作区说明

本目录按 arXiv 编号（去掉版本号 `vN`，并将旧编号中的 `/` 替换为 `_`）存放每篇论文的 Lean 4.8.0 形式化代码与说明文档。

## 工具链调用模板（Windows PowerShell）

本机已安装 Lean 4.8.0 与部分预编译的 Mathlib 4.8.0（无顶层 `Mathlib.olean`，按模块按需导入）：

```powershell
$lean = if ($env:LEAN_EXE) { $env:LEAN_EXE } else { "$env:TEMP\IsingLean480\lean-4.8.0-windows\bin\lean.exe" }
$m    = if ($env:MATHLIB4_DIR) { $env:MATHLIB4_DIR } else { "$env:TEMP\ising-mathlib4-v4.8.0" }
$env:LEAN_PATH = @(
  "$m\.lake\build\lib",
  "$m\.lake\packages\aesop\.lake\build\lib",
  "$m\.lake\packages\batteries\.lake\build\lib",
  "$m\.lake\packages\importGraph\.lake\build\lib",
  "$m\.lake\packages\proofwidgets\.lake\build\lib",
  "$m\.lake\packages\Qq\.lake\build\lib",
  "$m\.lake\packages\Cli\.lake\build\lib"
) -join ';'

& $lean formal-audit\lean\2610.17797\Audit.lean
```

## 批量验证

运行本目录下的 `check_all.ps1` 会编译所有 `lean/*/*.lean` 文件，并将完整输出（含 `#print axioms` 公理审计报告）写入 `..\logs\<id>.log`，同时汇总通过率与 `sorry` 检查结果：

```powershell
powershell -ExecutionPolicy Bypass -File formal-audit\lean\check_all.ps1
```

## 形式化约定

1. **零 `sorry` 原则（对已证明定理与反例）**：所有代数恒等式、反例证伪、逻辑缺口定位与严格定理均需完全机证，并通过 `#print axioms` 核查仅依赖标准公理（`propext`, `Classical.choice`, `Quot.sound`）。
2. **显式假设**：论文依赖的外部严格界（例如 Reehorst 2026 的认证 bootstrap 区间、Qiu 2026 的严格临界点界、或前作未证命题）在陈述中作为显式假设或命名 `structure` 传入，不偷偷引入无证明 `axiom`。
3. **独立可编译**：每篇论文目录下的 `Audit.lean` 尽量独立自包含，可直接用 `lean.exe` 单文件核验。
