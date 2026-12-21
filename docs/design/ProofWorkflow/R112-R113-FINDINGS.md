# 一次执行，哪些事实能被后面的证明直接使用

给定一次调用，程序、函数、实参、初始堆、返回值和最终堆共同确定
[`CallEvidence`](../../../Complexity/Language/Verification/CallEvidence.lean)。
这里没有字宽或预算。假设先后调用两次，堆依次为 `h₀ → h₁ → h₂`。
第二次的证书要求在 `h₁` 上满足契约。第一份契约如果保证了数组内容，
就可以把这个保证交给第二次。仅有数组句柄相同还不够。

## 选哪一个入口

| 已有证明 | 下一步 |
| --- | --- |
| 已有单次成功的方程，要研究执行路径 | 用 `induction success using P.f.induct_cert`。每个实际到达的调用都有证书，直接自递归还带归纳假设。 |
| 已有函数契约和输入条件，要取得一次成功执行 | 用 `total.evidence args heap input`，同时取出实际结果、堆和后置条件。 |
| 已有一个实际调用，又想使用另一个契约 | 用 `call.post total input`。需要证明这个契约在本次入口成立。 |
| 从合法输入证明递归一定成功 | 用 [`FunctionTotal.verify_evidence`](../../../Examples/Language/CallDescent.lean)。作者提供良基关系、下降及调用域。 |
| 已有带数学索引的访问关系 | 用 [`certified_fold%`](../../../Examples/Language/SegmentBeats/Machine/Source.lean) 复用原有递归消去规则。 |
| 已有按数学对象下降的归纳原理 | 用 [`certified_fold% via`](../../../Examples/Language/Splay/Correctness.lean)，把分支和归纳假设交给后续证明。 |
| 已有带后置条件的测量 | 用 [`ArenaReturnsWith`](../../../Complexity/Computability/Ram/Compiler/Language/Arena/Measured/ReturningPost.lean) 把结果和最终堆带过局部绑定，直到机器执行。 |

## 三个完整入口实际复用了什么

**[Splay](../../../Examples/Language/Splay/Complete/Result.lean)**。
过去正确性和资源证明都从树下降规则开始。现在给一次下降选择两个命题。
源证明在每个孙子树获得可调用的契约。资源证明获得原来的归纳假设、
子树证书和父树证书，继续使用已经证明的搜索进度和旋转预算。
保留了更宽的资源域。即使给出表示关系，仍需单独满足正确性要求的
节点唯一性和存储分离。序列证明只需做一次势能求和，就能推出统一的对数界。

**[Segment Tree Beats](../../../Examples/Language/SegmentBeats/Initial.lean)**。
第一次尝试需要在私有折叠定理中重写所有构造器参数。
现在生成器读取 `Visit.rec`。分裂分支中，左、右子调用的精确结果和堆
与相应的资源归纳假设成对出现。右侧只能从左侧返回的堆开始。
工作量累计两个子调用，栈空间按同层最大深度复用。作者仍要证明
何时可以剪枝、何时必须下推、访问数的摊还界及中间乘积不会溢出。

**[后缀自动机](../../../Examples/Language/SuffixAutomaton/Sequence/Compiled.lean)**。
旧实现已经共享了循环不变量和下降度量。重复出现在循环外部。
原先资源证明丢弃了已知的返回值和表内容，启动时重新调用功能正确性证明。
现在 `coreWithResult` 保留这两个事实，并把每次真实执行得到的存储状态
交给下一次。[`Array.WriteEffect`](../../../Complexity/Data/Array/WriteEffect.lean)
把连续写入合成对每个地址的影响。在同一地址上以后写为准。
作者还要证明列号、容量和地址分离，才能得到未修改区域的保证。

## 边界

* 对已成功执行的归纳无法推出任意合法输入都成功。最终的返回值定理
  也无法反推出实际用了多少步。编译器计费、字宽和机器启动仍要有依据。
* 共享的是证明结构和已证明的事实。Lean 检查耗时需要单独测量。
* 数学上的树下降规则和 `Visit` 仍由作者给出。生成器没有从源码
  猜出表示关系、摊还势函数或递推不等式。依赖子证明本身的构造器
  字段、嵌套递归和跨函数互递归也超出了当前折叠接口的范围。
* [R112](R112.md) 记录构建与依赖检查，[R113](R113.md) 记录怎样把
  源证明和成本证明一起交给现有的启动接口。

## 从证书启动

对于已经同时给出源性质和资源界的证明，现有 `ram_execute` 直接接收
一份证书。区间更新用 `ram_execute launch using run.certified as out post same paid`。
Splay 在同一个接口上再提供代码覆盖和合法输入。两边都要满足各自的
前置条件。若已经分别证明源性质和成本，仍可用原来的双参数写法。

最终版在 WSL 通过了库、示例、手册联合构建，共 3,978 个构建任务。
三个入口的公开类型与原版打印结果一致，公理只有 `propext`、
`Classical.choice` 和 `Quot.sound`。拒绝检查包括用旧堆启动第二次
调用、缺少严格下降、未证明字宽及栈深、缺少下标条件和用错被调用函数的契约。
