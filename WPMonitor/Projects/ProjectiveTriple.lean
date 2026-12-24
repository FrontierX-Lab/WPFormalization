import WPFormalization.Geometry.ActualIntrinsicMatchingBaseChange
import WPFormalization.Geometry.ActualGlobalBoundaryLabelPartitions
import WPFormalization.Geometry.Node.ActualProjectiveLineO1Sheaf
import WPFormalization.Geometry.Node.ProjectiveZeroMarkedSchemeRigidity
import WPFormalization.Geometry.NormalizationPolePushforward
import VersoBlueprint
import WPFormalization.Topology.Clutching.EquatorLogIntegral
import WPFormalization.Topology.Clutching.ClosedIntervalLogIntegral
import WPFormalization.Geometry.ClutchingIntegerModels
import WPFormalization.Geometry.ClutchingHyperplaneMarked
import WPFormalization.Geometry.ClutchingClassification
import WPFormalization.Geometry.CanonicalEquatorConnection
import WPFormalization.Geometry.CanonicalConnectionTransition
import WPFormalization.Analysis.Cohomology.ProjectiveTwoDiskIntegral
import WPFormalization.Analysis.Cohomology.DiskCenteredStokes
import WPFormalization.Analysis.Cohomology.ConnectionTwoDiskCurvature
import WPFormalization.Topology.Clutching.ComplexDiskExtension
import WPFormalization.Topology.Clutching.ComplexBoundaryGauge
import WPFormalization.Topology.Clutching.ClutchingPlaneGauge
import WPFormalization.Geometry.LineCurvatureDifference
import WPFormalization.Geometry.ConcreteLineConnectionSmooth
import WPFormalization.Geometry.ActualLineConnectionCurvature
import WPFormalization.Analysis.Cohomology.RealTotalComparison
import WPFormalization.Analysis.Cohomology.RealTopCupComparison
import WPFormalization.Analysis.Cohomology.RealTopCohomology
import WPFormalization.Analysis.Cohomology.ProjectiveDualNumbers
import WPFormalization.Analysis.Cohomology.ExactTopForms
import WPFormalization.Analysis.Cohomology.ComplexTopCohomology
import WPFormalization.Analysis.Cohomology.CompactPlanePrimitive
import WPFormalization.Analysis.Cohomology.ActualRingPairing
import WPFormalization.Topology.Clutching.PuncturedLoopClassification
import WPFormalization.Topology.Clutching.MarkedLocalFrames
import WPFormalization.Topology.Clutching.MarkedCotangentClutchingIntegral
import WPFormalization.Topology.Clutching.MarkedCotangentClutching
import WPFormalization.Topology.Clutching.MarkedComplexClutching
import WPFormalization.Topology.Clutching.MarkedClutchingHomotopy
import WPFormalization.Topology.Clutching.CircleFundamentalGroup
import WPFormalization.Geometry.MarkedCotangentMetricConnection
import WPFormalization.Geometry.MarkedCotangentHermitian
import WPFormalization.Geometry.MarkedCotangentCurvature
import WPFormalization.Geometry.MarkedCotangentConnection
import WPFormalization.Geometry.ConformalHyperplaneConnection
import WPFormalization.Geometry.ConformalGlobalMetric
import WPFormalization.Geometry.ConformalCurvaturePairing
import WPFormalization.Geometry.ConformalCurvature
import WPFormalization.Analysis.Cohomology.TopCohomology
import WPFormalization.Analysis.Cohomology.RealPairing
import WPFormalization.Analysis.Cohomology.RealDifferentialAlgebra
import WPFormalization.Analysis.Cohomology.RealCurvature
import WPFormalization.Analysis.Cohomology.RealComplexComparison
import WPFormalization.Analysis.Cohomology.ProjectiveIntegral
import WPFormalization.Analysis.Cohomology.LowCohomology
import WPFormalization.Analysis.Cohomology.GlobalPrimitive
import WPFormalization.Analysis.Cohomology.DifferentialAlgebra
import WPFormalization.Analysis.Cohomology.DegreeAssembly
import WPFormalization.Analysis.Cohomology.CurvaturePairing
import WPFormalization.Analysis.Cohomology.CupPairing
import WPFormalization.Geometry.ProjectiveMarkedCotangent
import WPFormalization.Geometry.HyperplaneSectionOrders
import WPFormalization.Geometry.HyperplaneGlobalCurvature
import WPFormalization.Geometry.HyperplaneGlobalConnection
import WPFormalization.Geometry.HyperplaneConnectionMetric
import WPFormalization.Geometry.HyperplaneConnectionCurvature
import WPFormalization.Geometry.HyperplaneComplexConnection
import WPFormalization.Geometry.FourPointCotangentHyperplane
import WPFormalization.Analysis.Cohomology.TensorCharacterization
import WPFormalization.Analysis.Cohomology.GlobalTwoCohomology
import WPFormalization.Analysis.Cohomology.EvenCohomology
import WPFormalization.Analysis.Cohomology.AtlasForms
import WPFormalization.Geometry.ProjectiveFourPointDerivativeBundle
import WPFormalization.Geometry.ProjectiveFourPointLocalModels
import WPFormalization.Geometry.ProjectiveNodalCotangentFiber
import WPFormalization.Geometry.ProjectiveAllLabels
import WPFormalization.Geometry.ProjectiveConfigurationForget
import WPFormalization.Geometry.ProjectiveTriple

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-PROJECTIVE-TRIPLE · Actual labeled projective configurations" =>

This is a concrete configuration-quotient subgoal of the actual-object work.
It does not construct a Deligne--Mumford stack or identify the quotient with that stack.

:::definition "s2:triple:configuration" (lean := "WP.Geometry.ProjectiveTriple.Configuration, WP.Geometry.ProjectiveTriple.standard")
Configurations are actual embeddings of three labels into the projective line OnePoint K,
with the PGL2 action transported from Mathlib's projectivization equivalence.
:::

:::theorem "s2:triple:normalization" (lean := "WP.Geometry.ProjectiveTriple.existsUnique_normalizing_pgl") (uses := "s2:triple:configuration")
Every ordered distinct triple has a unique projective transformation sending it to infinity,
zero and one. Explicit invertible matrices supply existence.
:::

:::theorem "s2:triple:stabilizer" (lean := "WP.Geometry.ProjectiveTriple.smul_eq_self_iff") (uses := "s2:triple:normalization")
Every labeled distinct triple has trivial projective stabilizer. The proof distinguishes
the scalar GL2 stabilizer from the trivial PGL2 stabilizer.
:::

:::theorem "s2:triple:quotient" (lean := "WP.Geometry.ProjectiveTriple.OrbitQuotient, WP.Geometry.ProjectiveTriple.quotientEquivPUnit") (uses := "s2:triple:normalization, s2:triple:stabilizer")
The actual orbit quotient is equivalent to a singleton. The object is first constructed as
a quotient of configurations; it is not defined to be a singleton. Stable-curve identification,
fundamental classes and intersection normalization remain separate obligations.
:::

:::theorem "s2:triple:quadruple" (lean := "WP.Geometry.ProjectiveQuadruple.complexQuotientHomeomorph") (uses := "s2:triple:normalization, s2:triple:stabilizer")
The actual four-label PGL2 orbit quotient, with its natural quotient topology, is homeomorphic
to the ordinary complex line minus zero and one via the actual cross ratio. Its inverse
is the orbit of the actual standard configuration; the topology is not defined by this equivalence.
:::

:::theorem "s2:triple:finite-configuration" (lean := "WP.Geometry.ProjectiveConfiguration.quotientEquivParameter, WP.Geometry.ProjectiveConfiguration.complexQuotientHomeomorphAffineLocus") (uses := "s2:triple:quadruple")
For every n, actual ordered embeddings of 3+n labels are classified by the normalized
n distinct affine coordinates avoiding zero and one. Over the complex numbers this is a
homeomorphism for the original product/subtype configuration topology and original orbit
quotient topology, including n equal to zero or one.
:::

:::theorem "s2:triple:analytic" (lean := "WP.Geometry.ProjectiveConfiguration.complexCoordinates_isOpenEmbedding, WP.Geometry.ProjectiveConfiguration.complexGlobalChart, WP.Geometry.ProjectiveConfiguration.complexCoordinates_analytic, WP.Geometry.ProjectiveConfiguration.realCoordinates_analytic, WP.Geometry.ProjectiveConfiguration.complex_tangent_finrank, WP.Geometry.ProjectiveConfiguration.real_tangent_finrank, WP.Geometry.ProjectiveConfiguration.complexQuotientMeasurableEquivAffineLocus") (uses := "s2:triple:finite-configuration")
The same quotient has an actual analytic chart onto the open collision-free affine locus.
The existing natural topology and Borel structure are preserved; complex and real tangent
dimensions are exactly n and 2n. No DM compactification, stack or geometric intersection
class is supplied by this open configuration construction.
:::

:::theorem "s2:triple:fixed-anchor-maps" (lean := "WP.Geometry.ProjectiveConfiguration.forget, WP.Geometry.ProjectiveConfiguration.forget_complex_analytic, WP.Geometry.ProjectiveConfiguration.forget_real_analytic, WP.Geometry.ProjectiveConfiguration.forget_measurable, WP.Geometry.ProjectiveConfiguration.relabel_complex_analytic") (uses := "s2:triple:analytic")
Actual restriction of labels descends to the original orbit quotient. When the first three
anchors are retained, its coordinates are linear coordinate selection, giving analytic and
measurable forgetting and tail-relabeling maps. Arbitrary anchor changes are supplied by the all-label construction below; analyticity of the full unreduced configuration projection remains open.
:::



:::theorem "s2:triple:all-labels" (lean := "WP.Geometry.ProjectiveConfiguration.selected_crossRatio_analytic, WP.Geometry.ProjectiveConfiguration.allForget, WP.Geometry.ProjectiveConfiguration.allForget_comp, WP.Geometry.ProjectiveConfiguration.allForget_complex_analytic, WP.Geometry.ProjectiveConfiguration.allForget_measurable, WP.Geometry.ProjectiveConfiguration.allRelabelHomeomorph, WP.Geometry.ProjectiveConfiguration.allRelabel_complex_analytic, WP.Geometry.ProjectiveConfiguration.allRelabel_symm_complex_analytic, WP.Geometry.ProjectiveConfiguration.anchorChart, WP.Geometry.ProjectiveConfiguration.anchorChart_mem_maximalAtlas, WP.Geometry.ProjectiveConfiguration.anchorChart_transition_analytic") (uses := "s2:triple:analytic, s2:triple:fixed-anchor-maps")
All-label restrictions, permutations and arbitrary normalization-anchor changes are actual analytic maps of the unchanged natural configuration orbit quotient. Composition and all anchor-chart transitions are proved, including zero free labels. No raw configuration manifold projection, compactified moduli space or intersection realization is supplied.
:::

:::theorem "s2:triple:nodal-family" (lean := "WP.Geometry.ProjectiveNodal.smoothFiberHomeomorph, WP.Geometry.ProjectiveNodal.nodeGluingHomeomorph, WP.Geometry.ProjectiveNodal.mark_injective_iff, WP.Geometry.ProjectiveNodal.affineTotal_isOpenEmbedding, WP.Geometry.ProjectiveNodal.parameter_affineTotal_critical_iff") (uses := "s2:triple:quadruple")
The same projective equation xy=t defines genuine fibers in P1 times P1. The zero fiber is the actual gluing of two projective lines at one node, and the finite chart is the ordinary smoothing. The four original marks are distinct exactly for t not equal to 1. The base remains the affine complex line.
:::

:::theorem "s2:triple:nodal-global" (lean := "WP.Geometry.ProjectiveNodal.equation_isClosed, WP.Geometry.ProjectiveNodal.parameter_isProperMap, WP.Geometry.ProjectiveNodal.totalChart_transition_source, WP.Geometry.ProjectiveNodal.totalChart_transition_analytic, WP.Geometry.ProjectiveNodal.parameter_complex_analytic, WP.Geometry.ProjectiveNodal.sectionMap_complex_analytic, WP.Geometry.ProjectiveNodal.parameterDifferential_comp_sectionDifferential, WP.Geometry.ProjectiveNodal.markingCotangentFiber_finrank") (uses := "s2:triple:nodal-family")
Closedness of the actual total space proves the original projection proper. Two genuine fiber-infinity charts complete the three-chart analytic atlas on the original topology, with all nine transitions. The parameter and all four sections are globally analytic. The actual parameter differential kernels at marks and their algebraic duals have complex dimension one. These are pointwise fibers, not a psi line bundle; parameter infinity, the marking collision at t=1, flatness and the universal stable family remain unresolved in this batch.
:::



:::theorem "s2:triple:fourpoint-global" (lean := "WP.Geometry.ProjectiveNodal.fourPointParameter_isProperMap, WP.Geometry.ProjectiveNodal.smoothGlobalFiberHomeomorph, WP.Geometry.ProjectiveNodal.boundary_section_on_left_iff, WP.Geometry.ProjectiveNodal.fourPointSection_injective, WP.Geometry.ProjectiveNodal.fourPointSections_disjoint, WP.Geometry.ProjectiveNodal.fourPointSection_avoids_all_nodes, WP.Geometry.ProjectiveNodal.globalNodeChart_isOpenEmbedding, WP.Geometry.ProjectiveNodal.globalNodeChart_parameter, WP.Geometry.ProjectiveNodal.globalSmoothConfiguration_crossRatio") (uses := "s2:triple:nodal-global")
Three actual stable patches glue with their original quotient topology over all of OnePoint C. The true projection is proper; the fibers at 0, 1 and infinity are the genuine nodal pairs with their exact label splits. Four global sections are distinct and avoid every node. Smooth fibers retain their original cross-ratio parameter and arbitrary moving point.
:::

:::theorem "s2:triple:fourpoint-analytic" (lean := "WP.Geometry.ProjectiveNodal.fourPointPatchTransition_analytic, WP.Geometry.ProjectiveNodal.fourPointParameter_analytic, WP.Geometry.ProjectiveNodal.fourPointSection_analytic, WP.Geometry.ProjectiveNodal.markedAmbient_analyticBundle, WP.Geometry.ProjectiveNodal.markedAmbient_fiber_actual, WP.Geometry.ProjectiveNodal.fourPointDifferential_split, WP.Geometry.ProjectiveNodal.fourPoint_vertical_at_mark_finrank, WP.Geometry.ProjectiveNodal.markedDifferentialSection_analytic") (uses := "s2:triple:fourpoint-global")
The unchanged glued total space has a genuine global complex atlas. Its original projection and four sections are analytic. The marked ambient tangent is the actual pullback bundle, and the actual parameter mfderiv is a globally analytic section of Hom to the genuine base tangent bundle. Pointwise kernel dimension one is proved. This batch contains no kernel/dual line bundle, flatness, universal moduli property, Chern class or psi integral.
:::

:::theorem "s2:r7:fourpoint-cotangent-o1" (lean := "WP.Geometry.ProjectiveNodal.markedCotangent_analyticBundle, WP.Geometry.ProjectiveNodal.markedCotangent_actual_fiber, WP.Geometry.ProjectiveNodal.markedCotangent_relativeQuotient, WP.Geometry.ProjectiveNodal.markedCotangentHyperplaneHomeomorph, WP.Geometry.ProjectiveNodal.markedCotangentHyperplaneHomeomorph_proj, WP.Geometry.ProjectiveNodal.markedCotangentHyperplaneHomeomorph_analytic, WP.Geometry.ProjectiveNodal.markedCotangentHyperplaneHomeomorph_symm_analytic, WP.Geometry.ProjectiveLineBundle.ambientFormSection_unique_simple_zero")
在原全 OnePoint ℂ 四点 proper 解析族与同一拓扑上，以原 parameter mfderiv 的实际核构造沿每个标记的 kernel 线丛，使用 induced topology 与真实解析 frame/transition；其连续复线性 Hom dual 构成原 marked relative cotangent 解析线丛，证明真实 fiberwise exact sequence 与 relative quotient。构造同一基底的 actual tautological subspace 及 Hom dual O(1)，证明由非零 ambient linear form 给出的真实解析截面有唯一一阶零点。以原 moving projection 的实际 mfderiv、全部十二 local gauge 及 overlap 相容性，给每个 a:Fin4 一个同基底 fiberwise complex-linear、双向解析的 marked cotangent≃O(1) 等价。

exact sequence 仍是 fiberwise；不宣称全局 analytic exact-sequence morphisms、所有节点的 dualizing sheaf、flatness、万能 DM 模空间、Chern class/degree/psi integral/PsiTheory/DMClasses 或 IntersectionRealization。
:::


:::theorem "s2:r7:fubini-study-global-connection" (lean := "WP.Geometry.FubiniStudy.hyperplaneCovariantDerivative, WP.Geometry.FubiniStudy.hyperplaneCovariantDerivative_complex_smul, WP.Geometry.FubiniStudy.hyperplaneCovariantDerivative_metric, WP.Geometry.FubiniStudy.hyperplaneGlobalCurvature, WP.Geometry.FubiniStudy.curvaturePatchPullback_eq, WP.Geometry.FubiniStudy.hyperplaneGlobalCurvature_closed, WP.Geometry.FubiniStudy.hyperplaneGlobalCurvature_commutator, WP.Geometry.FubiniStudy.globalCurvature_patch_integral")
在实际原 O(1) dual-tautological bundle 上构造真实 Hermitian metric；其实际 chart fderiv 定义的局部 connection 在全部有效 overlap 相容，给同一底层实 PLine 上 Mathlib CovariantDerivative，证明真实微分截面的 chart-choice independence、实 Leibniz、全部常复标量保持及 metric law。构造原 intrinsic tangent 上真实全局连续 alternating 2-form，证明每个原 chart 的实际 mfderiv pullback、光滑性、extDeriv 闭性和局部 C² 截面对常坐标场的 commutator 识别。以原真实 Lebesgue density 和原 OnePoint pushforward measure 证明归一化积分1及 infinity 质量0，符号和 orientation 保持。

不提供 ContMDiffCovariantDerivative class、任意全局向量场 bracket curvature 一般式、全局 Stokes、Chern comparison 或 psi 积分；两 chart normalized integral1 不等于已证明的 Chern 交数。
:::


:::theorem "s2:r7:projective-derham-foundations" (lean := "WP.Geometry.Cohomology.ParityDifferential.evenToTotal_injective, WP.Geometry.ProjectiveDeRham.atlasDifferential_squared, WP.Geometry.ProjectiveDeRham.globalTensor_range_iff, WP.Geometry.ProjectiveDeRham.twoClass_eq_zero_iff, WP.Geometry.ProjectiveDeRham.curvatureAtlas_globalTensor, WP.Geometry.ProjectiveDeRham.curvatureClass_zero_iff_global_primitive, WP.Geometry.ProjectiveDeRham.local_connection_not_compatible")
对明确给定的 parity differential algebra，以真实 cycles 和 differential image ideal 构造 quotient cup ring、even commutative ring 及 functoriality。另对真实 normed space C∞ alternating forms，以 Mathlib extDeriv 构造 d²=0 和实际 range quotient；平面2-form 全闭且原 FS chart 曲率 locally exact。对同一原 real PLine，以真实 chart inversion fderiv 的 overlap pullback 构造全部 global smooth forms，证明其与 intrinsic smooth tangent tensor fields 的准确全像识别及原 exterior differential 相容；构造实际全局2-form modulo d1 range 的加性 H²，并把同一实际 O(1) curvature 放入该 quotient，证明 local connection forms 不粘合。

一般 DGA ring 未由此实例化为真实 global wedge algebra；不证明 Stokes、global integral descent、曲率 H² 类非零或 Chern comparison。局部 exact/class0 与全局非 exact 不能混同。
:::


:::theorem "s2:r7:projective-stokes-cup" (lean := "WP.Geometry.ProjectiveStokes.projective_stokes, WP.Geometry.ProjectiveStokes.normalizedPairing_curvatureClass, WP.Geometry.ProjectiveWedge.degreeForm_wedge, WP.Geometry.ProjectiveWedge.degreeForm_differential, WP.Geometry.ProjectiveWedge.projectiveDGA, WP.Geometry.ProjectiveWedge.twoClassInclusion_injective, WP.Geometry.ProjectiveWedge.normalizedCupPairing_curvatureCupClass, WP.Geometry.ProjectiveWedge.curvatureCupClass_square")
在原 OnePoint ℂ 的同一 smooth atlas 上，以真实 inversion Jacobian、真实分片 unity 和 Bochner 积分证明 global Stokes，积分降至原 H² quotient。构造所有次数实际 smooth alternating forms 的真实 wedge 与 exterior differential，证明 Leibniz、faithful total-form assembly 和实际 parity DGA/cup ring；原 additive H² 注入该 even quotient。同一原 O(1) 曲率的 normalized pairing=1、类非零及平方0由真实 Stokes 和积分得到。底层是复值 forms 的实代数；abstract rank2 coefficient algebra 只作证明工具，非替代几何。

不宣称 H² 积分同构、全部真实 cohomology ring 分类、topological Chern/Chern-Weil/DM 交数或 psi 积分；复值 forms 与实值 forms 后者另列。
:::


:::theorem "s2:r7:projective-real-h0-h1" (lean := "WP.Geometry.ProjectiveRealCohomology.realFormAlgebra_values, WP.Geometry.ProjectiveRealCohomology.realToComplexEven_injective, WP.Geometry.ProjectiveRealCohomology.normalizedCurvatureForm_globalTensor, WP.Geometry.ProjectiveRealCohomology.realEvenPairing_actual_real_integral, WP.Geometry.ProjectiveRealCohomology.realEvenPairing_curvature, WP.Geometry.ProjectiveRealCohomology.realCurvatureClass_square, WP.Geometry.ProjectivePoincare.global_zero_unique_constant, WP.Geometry.ProjectivePoincare.global_one_exact, WP.Geometry.ProjectivePoincare.global_real_one_exact, WP.Geometry.ProjectivePoincare.every_one_class_zero, WP.Geometry.ProjectivePoincare.global_real_zero_constant")
对同一实际 P1 的 global forms，以共轭固定条件准确识别所有 tensor values 为实数的真实实值 DGA；通过实际 primitive 的共轭平均证明 real→complex even cohomology 注入。同一 intrinsic iF/(2π) 是实值曲率且真实实 Bochner pairing=1，其类非零、平方0。以真实局部积分 primitive 和连通 punctured overlap 粘合，证明所有 closed global zero-form 是唯一常数、所有 closed global one-form 有实际 global primitive，实值与复值均成立，原 kernel/image H1 quotient 为零。

原 actual P1 上的 H0/H1 与 real comparison；不包含尚未纳入本批的 compact-plane primitive、H² integral iso、完整 cohomology classification 或任何 DM/Chern 比较。
:::


:::theorem "s2:r7:marked-metric-connection" (lean := "WP.Geometry.MarkedFubiniStudy.markedNormSq_pos, WP.Geometry.MarkedFubiniStudy.markedTotalNormSq_continuous, WP.Geometry.MarkedFubiniStudy.markedCovariantDerivative, WP.Geometry.MarkedFubiniStudy.markedCovariantDerivative_transport, WP.Geometry.MarkedFubiniStudy.markedCovariantDerivative_metric, WP.Geometry.MarkedFubiniStudy.markedCovariantDerivative_complex_smul, WP.Geometry.MarkedFubiniStudy.markedCurvatureAction_commutator, WP.Geometry.MarkedFubiniStudy.markedCurvatureCoefficient_integral")
沿原全四点族每个 a:Fin4，原 mfderiv 核的实际 Hom dual 余切线丛保持原 topology；将同基底 O(1) 解析识别用于构造其正定连续 Hermitian metric 和真实 Mathlib 实 CovariantDerivative。证明实际截面的 metric Leibniz 与常复标量相容、连接的同对象 transport，以及真实局部 C² 截面常坐标向量的 curvature commutator。曲率是实际 fiber conjugation，原真实 chart density 的 normalized integral 为1。

真实 metric/connection 和局部 commutator，不声称未打包的 ContMDiffCovariantDerivative class、任意 global vector-field bracket curvature、Chern class 或几何 psi integral。
:::


:::theorem "s2:r7:marked-clutching-homotopy" (lean := "WP.Geometry.MarkedClutching.coordinate_winding, WP.Geometry.MarkedClutching.frame_winding, WP.Geometry.MarkedClutching.marked_curvature_integral_eq_clutching_winding, WP.Geometry.MarkedFrameInvariance.winding_localFrameBoundaryMap, WP.CircleLift.circleFundamentalGroupEquiv, WP.ComplexPhaseHomotopy.puncturedFundamentalGroupEquiv, WP.ComplexPhaseHomotopy.hyperplaneComplexClutching_eq_marked, WP.ComplexPhaseHomotopy.markedComplexClutching_homotopic, WP.Geometry.MarkedFrameInvariance.markedCotangent_section_has_zero, WP.Geometry.MarkedFrameInvariance.hyperplane_section_has_zero")
在原 PLine 的真实有限/倒数两个闭圆盘覆盖上，证明实际 O(1) 和四个原 marked cotangent 线的任意连续非零 local frames 给出同一 winding。严格区分 coordinate transition 1/z 的 winding−1 与 frame transition z 的+1，并以实际 contour integral 证明两者 log derivative 积分分别为±2πi。真实 Circle exp covering lift 给原 based-loop homotopy iff winding相同及原 fundamental group≃ℤ；实际 punctured complex plane 的强径向 homotopy 与原基本群保持一致。实际复 overlap ratio loops 在取phase前已通过同对象线丛识别相等，均给正生成元；因此原 O(1) 与每条 marked line 的任意连续全局截面必有零点。

只原 P1 此真实两圆盘覆盖及真实线丛的 clutching/homotopy；不提供一般 line-bundle classification、disk-extension、独立定义 integral Chern class、Chern-Weil 或全 DM/Psi。
:::


:::theorem "s2:r7:o1-conformal-connection" (lean := "WP.Geometry.ConformalChern.conformalPairing_self_pos, WP.Geometry.ConformalChern.conformalCovariantDerivative, WP.Geometry.ConformalChern.conformalCovariantDerivative_metric, WP.Geometry.ConformalChern.conformalCovariantDerivative_complex_smul, WP.Geometry.ConformalChern.conformalCurvature_actual_pullback, WP.Geometry.ConformalChern.conformalGlobalCurvature_commutator, WP.Geometry.ConformalChern.conformalCurvature_same_class, WP.Geometry.ConformalChern.conformalCurvature_actual_integral")
对任意原 PLine 上真实 C∞ 实函数 phi，在同一 actual O(1) fiber/topology 上构造 exp(phi)hFS 的正定 Hermitian metric。用真实(1,0)半微分与原 chart fderiv/mfderiv pullback 构造实际 Mathlib connection，证明原截面的 metric law 与常复标量相容。其真实曲率为 F+d(partial phi)，给全部原 chart pullback 与实际局部 commutator；曲率之差为真实 global exact form，因此原 H² class不变，实际 normalized Bochner integral为1。

明确输入真实 smooth conformal factor；不证明每个 Hermitian metric 均已如此表示，不提供 general smooth connection class、topological Chern comparison 或 DM 共同实现。
:::


:::theorem "s2:r9:projective-h2-integration" (lean := "WP.Analysis.CompactPlanePrimitive.exists_compact_primitive, WP.Geometry.ProjectiveH2Construction.projectiveIntegral_eq_zero_iff, WP.Geometry.ProjectiveH2Construction.projectiveH2IntegralEquiv, WP.Geometry.ProjectiveH2Construction.realProjectiveH2IntegralEquiv, WP.Geometry.ProjectiveH2Construction.realTopCupClass_eq_integral_curvature")
对真实平面上取值于完备实赋范空间的光滑紧支撑零积分系数，构造真实光滑紧支撑原函数；在既有同一 OnePoint ℂ、真实两图相容微分形式及实际 d 的商上，证明复/实顶次形式积分为零当且仅当 exact，构造原 ProjectiveH2 到 ℂ 的实线性积分同构和实 H² 到 ℝ 的同构，并识别同一归一化 O(1) 曲率类在既有 real cup ring 中的积分系数。

只针对同一实际P¹及其真实微分形式商；没有把模型环替换原商，没有实现全genus DM、整系数Chern类或原psi/κ交数。
:::


:::theorem "s2:r9:projective-cohomology-ring" (lean := "WP.Geometry.ProjectiveCohomologyComputation.realProjectiveDualNumberEquiv, WP.Geometry.ProjectiveCohomologyComputation.realProjectiveDualNumberEquiv_class, WP.Geometry.ProjectiveCohomologyComputation.realEvenDualNumberEquiv_curvature, WP.Geometry.ProjectiveCohomologyComputation.realTotalPairing_actual_integral, WP.Geometry.ProjectiveCohomologyComputation.real_total_pairing_nondegenerate")
在既有实际实值闭形式/边界商及不变的真实wedge杯积上，构造实总cohomology与DualNumber ℝ的代数同构；坐标为实际零次常值和真实Bochner顶次积分，同一归一化曲率类映为eps，积分坐标、杯积和非退化积分配对均保持。

源环仍是实际形式的商；此P¹计算不提供一般DM交环、整Chern识别或所有genus几何实现。
:::


:::theorem "s2:r9:o1-smooth-connection-class" (lean := "WP.Geometry.LineConnection.curvatureDifference_actual_fiber, WP.Geometry.LineConnection.fubiniStudy_smooth_connection, WP.Geometry.LineConnection.conformal_smooth_connection, WP.Geometry.LineConnection.actualCurvature_difference, WP.Geometry.LineConnection.actualCurvature_same_class, WP.Geometry.LineConnection.actualCurvature_integral")
对同一实际O(1)上的真正Mathlib光滑且复相容的联络，构造光滑全局差1-form及真实全局曲率2-form，证明其各原图pullback等于局部实际extDeriv、在原fiber上的C²常坐标方向commutator公式和曲率差=d(差1-form)。为原FS与任意真实光滑实共形因子的联络安装实际smooth实例，证明任意上述联络与同一FS曲率同类且实际归一化曲率积分为1。

正常smooth和复相容联络条件保留；commutator仅已证C²常坐标方向，不扩为任意向量场Lie bracket公式。此处仍非整Chern类/Chern-Weil与原DM ψ交数识别。
:::


:::theorem "s2:r9:clutching-disk-gauge" (lean := "WP.CircleLift.nonzero_complex_disk_extension_iff_winding_zero, WP.CircleLift.equal_winding_iff_ratio_disk_gauge, WP.CircleLift.exists_plane_gauge_pair")
对实际Circle到ℂ的连续处处非零边界函数，证明非零闭圆盘延拓存在当且仅当归一化phase绕数为零；两边界函数绕数相等等价于其比值的真实disk gauge。构造真实两整平面图上的非零连续gauge u₀,u₁，保留过渡z↦z⁻¹和u₀(z)/u₁(z⁻¹)=h(phase z)，且倒数图单位盘内u₁=1。

这是实际边界映射、延拓和gauge函数的结论；未构造新的actual clutching总线丛、未证明其与O(1)同构或一般线丛分类。
:::


:::theorem "s2:r10:projective-clutching-classification" (lean := "WP.Geometry.ComplexClutching.clutching_isomorphic_iff, WP.Geometry.ComplexClutching.integer_clutching_isomorphic_iff, WP.Geometry.ComplexClutching.clutching_integer_normal_form, WP.Geometry.ComplexClutching.clutching_hyperplane_iff, WP.Geometry.ComplexClutching.clutching_marked_cotangent_iff, WP.Geometry.ComplexClutching.clutchingMarkedCotangent_triangle")
由实际Circle上连续处处非零复边界函数，在原OnePoint ℂ及其两图上构造Mathlib原core总拓扑的真实复一维clutching线丛；证明该构造族的保底空间、逐fiber复线性homeomorphism存在当且仅当原covering winding相等。给出所有带符号整数的唯一normal form，并把winding=1的条件精确识别为与原实际O(1)及四条原marked relative cotangent总空间/fiber同构，保留实际交换三角。

分类只针对明确构造的实际clutching族；未证明所有任意线丛都属于该族，连续边界不自动给holomorphic结构或O(n)张量识别。未构造整Chern类/完整DM或一般psi交数。
:::


:::theorem "s2:r10:circle-logarithmic-winding" (lean := "WP.Analysis.WindingLogIntegral.intervalIntegrable_deriv_div_on, WP.Analysis.WindingLogIntegral.integral_deriv_div_eq_winding_on, WP.Analysis.WindingLogIntegral.equator_integral_eq_winding, WP.Analysis.WindingLogIntegral.normalized_equator_integral")
对真实复闭路h:\[0,1\]→ℂ，只要求闭区间ContDiffOn ℝ 1、处处非零和h(1)=h(0)，证明实际deriv h/h可积且积分恰为原normalizedComplexPath covering winding乘2πi，端点无需额外邻域可微。对原Circle边界函数按真实Circle.exp(2πt)参数化，识别同一normalizedLoop(phaseMap f)并给出1/(2πi)的精确归一化。

绕数是原covering-lift整数，非通过积分重新定义；本包独立不推出全局曲率/clutching/Chern比较或DM交数。
:::


:::theorem "s2:r10:o1-clutching-connection-transition" (lean := "WP.Geometry.LineConnection.actual_frame_transition, WP.Geometry.LineConnection.connectionChartForm_inverse_gauge, WP.Geometry.LineConnection.connectionEquator_inverse_hasDerivAt, WP.Geometry.LineConnection.connection_equator_integral_sum")
对原实际O(1)上Mathlib光滑且复相容联络D，证明原有限/倒数两图局部connection form在z≠0下的真实gauge law，保持实际fiber frame、z↦1/z的导数和−v/z对数项。沿原Circle.exp(2πt)正向赤道证明两图同向积分之和恰为−2πi，明确倒数图反向时的符号。

只登记真实transition和两条边界积分；此处不把它与其他批次自动组合为曲率-clutching/Chern比较，不扩为任意线丛或DM。
:::


:::theorem "s2:r10:projective-two-disk-integral" (lean := "WP.Geometry.ProjectiveDiskIntegral.projectiveIntegral_two_disks, WP.Geometry.ProjectiveDiskIntegral.actualCurvature_chart_density, WP.Geometry.ProjectiveDiskIntegral.actualCurvature_two_disks, WP.Geometry.ProjectiveDiskIntegral.actualCurvature_pairing_two_disks")
对原PLine两图相容的任意实际全局2-form及任意R>0，证明原projectiveIntegral等于有限图半径R与倒数图半径1/R两真实闭盘的积分和。对任意原实际光滑复相容O(1)联络，证明其真实curvature chart density是其自身局部connection form的实际extDeriv，并将同一原normalized H² pairing写成两盘积分。

保持实际global integral和同一quotient pairing；未把积分1作为分解前提，也未在本目标组合disk Stokes、clutching winding或整Chern识别。
:::


:::theorem "s2:r10:actual-complex-disk-stokes" (lean := "WP.Geometry.DiskStokes.integral_closedBall_extDeriv, WP.Geometry.DiskStokes.integral_closedBall_extDeriv_exp, WP.Geometry.DiskStokes.extDeriv_integrableOn_closedBall, WP.Geometry.DiskStokes.circle_integrand_intervalIntegrable")
对真实全局光滑实复值alternating 1-form a、任意复中心c及任意R≥0，证明实际Mathlib extDeriv a在真实closedBall(c,R)上的Bochner面积积分，等于真实正向圆周上a作用于actual deriv circleMap的区间积分；给出显式切向R·i·exp(iθ)及两侧实际可积性，包含R=0。

这里只覆盖原smoothForms的全局C∞平面1-form及真实圆盘；不声称一般C¹/manifold-with-boundary Stokes，也不自动给projective-clutching/Chern或DM比较。
:::




:::theorem "s2:node:coordinate-algebra" (lean := "WP.Geometry.NodeAlgebra.coordinateEquiv, WP.Geometry.NodeAlgebra.nodeResidue_eq_right")
对任意CommRing K且IsDomain K，在实际A=K\[X\]\[Y\]/(XY)与原点值相等的branchAlgebra K之间构造原K-algebra同构，并证明同一nodeResidue等于右分支原点评价。保留原商与两限制，不把等化子定义为待求核。

节点基础只在原实际 affine A/B/φ/ambient 上成立；不识别旧 OnePoint 射影/解析模型的结构层，不关闭一般 DM、ψ/κ/Chern、nef、WP 或 MAIN。
:::

:::theorem "s2:node:xy-flat-family" (lean := "WP.Geometry.NodeSmoothing.parameterMap_injective, WP.Geometry.NodeSmoothing.smoothingMorphism_flat") (uses := "s2:node:coordinate-algebra")
φ(T)=XY的真实单射仅需CommRing K；对Field K，证明同一Spec K\[X,Y\]→Spec K\[T\]的实际AlgebraicGeometry.Flat，模结构由φ.toAlgebra固定。不是旧射影/解析族flatness识别。

节点基础只在原实际 affine A/B/φ/ambient 上成立；不识别旧 OnePoint 射影/解析模型的结构层，不关闭一般 DM、ψ/κ/Chern、nef、WP 或 MAIN。
:::

:::theorem "s2:node:zero-fibre" (lean := "WP.Geometry.NodeBaseChange.baseChangeEquiv, WP.Geometry.NodeBaseChange.schemeZeroFiberNodeIso") (uses := "s2:node:coordinate-algebra, s2:node:xy-flat-family")
对任意CommRing K，以原φ和ev₀的具体Module证明R⊗\[K\[T\]\]K≃ₐ\[K\]旧A；对Field K，将同一Spec.map(φ)与Spec(ev₀)的真实categorical pullback识别为Spec A。两原投影相容保留为同一包支持证据。

节点基础只在原实际 affine A/B/φ/ambient 上成立；不识别旧 OnePoint 射影/解析模型的结构层，不关闭一般 DM、ψ/κ/Chern、nef、WP 或 MAIN。
:::

:::theorem "s2:node:nonzero-fibre" (lean := "WP.Geometry.NodeFibreAt.tensorLaurentEquiv, WP.Geometry.NodeFibreAt.nonzeroFibreSpecIso, WP.Geometry.NodeFibreAt.nonzeroFibre_smooth") (uses := "s2:node:xy-flat-family")
对Field K及c:K、c≠0，固定φ/ev\_c实际Module，构造tensor fibre与Mathlib LaurentPolynomial K的K-algebra同构、原categorical fibre的Spec同构，并证明该实际fibre→Spec K的pullback.snd Smooth。c≠0保持为前提；不称整个xy=t族Smooth或构造Gm群概形。

节点基础只在原实际 affine A/B/φ/ambient 上成立；不识别旧 OnePoint 射影/解析模型的结构层，不关闭一般 DM、ψ/κ/Chern、nef、WP 或 MAIN。
:::

:::theorem "s2:node:branch-map" (lean := "WP.Geometry.NodeBranchFinite.branchMorphism_proper, WP.Geometry.NodeBranchFinite.origin_fibre, WP.Geometry.NodeBranchFinite.xLocalizationEquiv, WP.Geometry.NodeBranchFinite.yLocalizationEquiv") (uses := "s2:node:coordinate-algebra")
在CommRing K且IsDomain K下，原A→K\[T\]²的Spec态射proper，原nodeOrigin的prime-spectrum点集纤维恰由左右origin kernels刻画；原inclusion的canonical X与Y Away.map分别为ring equivalence。有限整性、两点不等及Spec局部化相容是同一已审包支持证明；不冒充scheme fibre或normalization。

节点基础只在原实际 affine A/B/φ/ambient 上成立；不识别旧 OnePoint 射影/解析模型的结构层，不关闭一般 DM、ψ/κ/Chern、nef、WP 或 MAIN。
:::

:::theorem "s2:node:integral-closure" (lean := "WP.Geometry.NodeNormalization.node_isFractionRing, WP.Geometry.NodeNormalization.node_fixedFractionIntegralClosure, WP.Geometry.NodeNormalization.integralClosureEquiv") (uses := "s2:node:branch-map")
CommRing K且IsDomain K时，Q=Frac(K\[T\])²在指定A→B→Q标量下是A的实际总分式环；仅在Field K下证明同一B在固定FractionRing A内为IsIntegralClosure，并构造B≃ₐ\[A\]实际integralClosure A (FractionRing A)。不把乘积总分式环当单个field，不将Field整闭结论推广至任意domain。

节点基础只在原实际 affine A/B/φ/ambient 上成立；不识别旧 OnePoint 射影/解析模型的结构层，不关闭一般 DM、ψ/κ/Chern、nef、WP 或 MAIN。
:::

:::theorem "s2:node:normal-dense-open" (lean := "WP.Geometry.NodeNormalization.branch_stalk_normal, WP.Geometry.NodeNormalization.canonicalClosureMorphism_proper, WP.Geometry.NodeNormalization.canonicalClosureMorphism_restrict_separator_isIso, WP.Geometry.NodeNormalization.separator_basicOpen_dense") (uses := "s2:node:integral-closure, s2:node:branch-map")
Field K下，实际Spec B每个stalk是整闭整环，旧实际integralClosure的canonical Spec→Spec A态射proper且其真实morphismRestrict到D(x+y)是IsIso；CommRing+IsDomain K时原Spec A中的D(x+y)稠密。只登记实际stalk/canonical closuremap/dense restriction；不登记特定relativeNormalization对象、to/fromNormalization或其universal property。

节点基础只在原实际 affine A/B/φ/ambient 上成立；不识别旧 OnePoint 射影/解析模型的结构层，不关闭一般 DM、ψ/κ/Chern、nef、WP 或 MAIN。
:::



:::theorem "s2:node:relative-normalization" (lean := "WP.Geometry.NodeNormalization.relativeNormalizationIso, WP.Geometry.NodeNormalization.totalToBranches_normalizationIso, WP.Geometry.NodeNormalization.normalization_universal") (uses := "s2:node:integral-closure, s2:node:branch-map")
对任意 Field K，固定旧 A=K\[T\]\[U\]/(TU)、B=K\[T\]×K\[T\] 与 A 的真实总分式环，构造 Spec B ≅ (Spec(FractionRing A)→Spec A).normalization，识别旧 B→FractionRing A 的 Spec map 与 toNormalization；对任意同宇宙 scheme T 上的 integral factorization，保留因子态射及其相容等式，证明同时满足两个三角的态射存在唯一。

仅固定 DM12 的实际 affine relative normalization、proper Proj 节点与真实 P¹ 分量；不声称该 affine normalization 是全局 conic normalization，不包含新 categorical intersection4，不关闭一般 DM、ψ/κ、nef、WP 或 MAIN。
:::

:::theorem "s2:node:projective-proper-chart" (lean := "WP.Geometry.ProjectiveNode.structureMorphism_proper, WP.Geometry.ProjectiveNode.zChartNodeIso, WP.Geometry.ProjectiveNode.zChartNodeIso_base") (uses := "s2:node:coordinate-algebra")
对任意 CommRing K，实际 Proj(K\[X,Y,Z\]/(XY)) 的指定结构态射到 Spec K 是 proper；另在 IsDomain K 下，实际 Z basicOpen scheme 经 HomogeneousLocalization.Away 与同一旧节点商 Spec A 同构，且 chart 与 ground-K 结构态射交换。

仅固定 DM12 的实际 affine relative normalization、proper Proj 节点与真实 P¹ 分量；不声称该 affine normalization 是全局 conic normalization，不包含新 categorical intersection4，不关闭一般 DM、ψ/κ、nef、WP 或 MAIN。
:::

:::theorem "s2:node:projective-p1-components" (lean := "WP.Geometry.ProjectiveNodeComponents.componentMorphism_isClosedImmersion, WP.Geometry.ProjectiveNodeComponents.componentMorphism_cover, WP.Geometry.ProjectiveNodeComponents.componentMorphism_affineBranch") (uses := "s2:node:projective-proper-chart, s2:node:branch-map")
对任意 CommRing K，两个实际 Proj(K\[U,V\]) 到同一射影节点的指定 componentMorphism 都是闭浸入，两个 scheme 点像覆盖；另在 IsDomain K 下，两个实际 P¹ 标准图的态射与旧 affine 节点左右 branch 的 Spec map 经 nodeChartEmbedding 逐一交换。点像覆盖不是 categorical intersection 或全局 normalization 的结论。

仅固定 DM12 的实际 affine relative normalization、proper Proj 节点与真实 P¹ 分量；不声称该 affine normalization 是全局 conic normalization，不包含新 categorical intersection4，不关闭一般 DM、ψ/κ、nef、WP 或 MAIN。
:::

:::theorem "s2:dm-global20:categorical-component-intersection" (lean := "WP.Geometry.NodeIntersection.global_isPullback")
对原 CommRing K 且 IsDomain K，实际两条 P¹ 分量映射在同一 XY=0 conic 上的 categorical intersection 是 Spec K。两条投影都是原 projectiveOrigin，映到原公共 nodeSection；正式 IsPullback 包含全部测试 scheme 的唯一因子分解。
:::

:::theorem "s2:dm-global20:actual-branch-cover" (lean := "WP.Geometry.ProjectiveBranchCover.coverMorphism_finite, WP.Geometry.ProjectiveBranchCover.coverMorphism_proper, WP.Geometry.ProjectiveBranchCover.coverMorphism_surjective, WP.Geometry.ProjectiveBranchCover.source_stalk_normal")
在 CommRing K 上，原两 P¹ 的实际 Scheme coproduct 到同一 projective conic 的 coverMorphism 是 finite、proper 且 surjective。对 Field K，逐个实际 stalk 证明 integrally closed domain；这保持与上述同一个 Source，而不是给不连通 coproduct 添加全局 domain 结构。
:::

:::theorem "s2:dm-global20:same-generic-global-normalization" (lean := "WP.Geometry.ProjectiveNormalization.normalizationIso, WP.Geometry.ProjectiveNormalization.coverNormalization_universal")
对 Field K，固定 F=FractionRing K\[T\] 与产品环 Q=F×F，取原 g:Spec Q→conic。构造同一 g 的实际相对 normalization 与原 Source 的同构，并保留原 generic、structure 和 K 三角。对任意 scheme T、integral f₂:T→conic 及真实因子分解 g=f₁≫f₂，证明 Source→T 同时满足两个原三角的态射存在唯一。
:::

:::theorem "s2:dm-global20:all-standard-normalization-charts" (lean := "WP.Geometry.ProjectiveNormalization.standardNormalizationIso_snd, WP.Geometry.ProjectiveNormalization.standardNormalizationIso_generic, WP.Geometry.ProjectiveNormalization.standardNormalizationIso_ground")
对全部 i∈Fin 3 的真实标准基本开 D₊(Xᵢ)，同一 g 的相对 normalization 与原 Source 的 categorical pullback 由实际同构识别。逐式保留原 structure、generic 和 ground K 三角，因此 X/Y 无穷远图与 Z 节点图使用同一套实际对象和原标量映射。
:::

本 DM global20 范围说明：仅接入固定 XY=0 projective conic、原两 P¹ 分量、同一产品 generic source 及其实际相对 normalization。Q=Frac(K\[T\])×Frac(K\[T\]) 始终作为产品环处理，不作为 field 或全局 domain；无穷远标量用实际 reciprocal 与同一 inverse-coordinate algebra，逐字保留原构造。normalizerFlip 是原 J 与 sourceFlip 的 equivariant involution，未声称它 over-conic。三个真实根合计覆盖20源；GlobalNormalization 根只覆盖18源，ProjectiveNodeIntersection 与 ProjectiveBranchNormalStalks 各自作为独立结果保留，不声称它们属于每个 global claim 的必要证明闭包。未构造一般 DM moduli、universal family 或稳定性；未声称完成 family 在0的几何 fiber 识别、ψ/κ/Chern 积分、nef 或实际 WP/MAIN 共同实现，原延期根减少0。

:::theorem "s2:dm-family28:smoothing-proper-flat" (lean := "WP.Geometry.ProjectiveSmoothing.structureMorphism_proper, WP.Geometry.ProjectiveSmoothing.structureMorphism_flat")
保持 B=K\[T\] 与原总空间 Proj(B\[X,Y,Z\]/(XY−TZ²)) 的实际 p。证明 p proper，并以原 XYZ 标准开和同一 B 标量给 Field 情况的 global Flat。
:::

:::theorem "s2:dm-family28:zero-fibre-identification" (lean := "WP.Geometry.ProjectiveZeroFiber.zeroFibreIso, WP.Geometry.ProjectiveZeroFiber.specialization_isPullback")
对原 Field K，固定 literal F₀=p×SpecK\[T\]SpecK 及原 comparison j。实际构造 C₀≅F₀，并证明原 specialization、p、zeroPoint 与 C₀ 的 K 结构组成同一 categorical pullback，保留两投影与 K 图。
:::

:::theorem "s2:dm-family28:nonzero-fibre-smooth" (lean := "WP.Geometry.ProjectiveScalarFibre.structureMorphism_proper, WP.Geometry.ProjectiveScalarFibre.structureMorphism_flat, WP.Geometry.ProjectiveScalarFibre.structureMorphism_smooth")
在同一原 p 上，任意 c:K 的 literal categorical F\_c→SpecK proper 且 flat；只有明确保留 c≠0 时，由真实三个 base-changed charts 推原 q\_c smooth。
:::

:::theorem "s2:dm-family28:four-marks-disjoint-smooth" (lean := "WP.Geometry.ProjectiveMarkedSmoothing.marksIntersection_isEmpty, WP.Geometry.ProjectiveMarkedSmoothing.marks_preimage_smoothLocus")
对 Field K，在真实 U=D(T−1) 上取原 p 的 categorical base change 和同一原四 sections 的 canonical lifts。不同标签的真实 categorical 交为空；每个标记的 relative smoothLocus 原像为 top。保留原 p／四 sections／B／K 的结构图。
:::

:::theorem "s2:dm-family28:zero-mark-normalization" (lean := "WP.Geometry.ProjectiveZeroMarkedPoints.conicMark_infinity, WP.Geometry.ProjectiveZeroMarkedPoints.conicMark_moving, WP.Geometry.ProjectiveZeroMarkedPoints.restrictedZeroMark_eq, WP.Geometry.ProjectiveNormalizationMarkedPoints.branch_special_points")
固定原四 sections 在 T=0 的 zeroMark，经上述同一 zeroFibreIso.inv 到原 C₀。X 支标签0/3恰∞/1，Y 支1/2恰∞/1；旧 U 的相同受限标记专化就是同一 zeroMark。原 genericMap.normalization 通过既有实际 coproduct normalizationIso 的 lift，在每支的 node0／mark1／mark∞ 保持 fromNormalization、F₀、total、K 图且两两不交。
:::

本 family28 范围说明：所有结论使用同一原 XY−TZ² 族 p、原 categorical fibers、U=D(T−1) 的同一 base change 与原四 marks。CommRing／Field、c≠0 和 i≠j 等条件按各原完整类型保留；非零 fiber smooth 不表示含节点的整个族 smooth，marks 的光滑性只沿实际相对 smooth locus。T=0 识别沿同一旧 C₀、zeroFibreIso 及同一 genericMap 的真正 normalization，产品 generic source 仍是产品环，不当 Field／Domain。每支 node0／mark1／mark∞ 的识别与互异不提供稳定性、有限自同构、连通性或 genus，更不完成一般 DM、ψ／κ／Chern／nef、实际 WP／MAIN；原延期根不减少。

:::theorem "s2:dm-fibre8:nonzero-scalar-p1" (lean := "WP.Geometry.NonzeroProjectiveLine.fibreIso, WP.Geometry.NonzeroProjectiveLine.fibreIso_inv_eq_lift, WP.Geometry.NonzeroProjectiveLine.parameterization_ground")
对任意 Field K 和 c≠0，实际构造原 categorical scalar fibre 与同一原 P¹ 的同构；其逆映射是由原 parameterization 和 ground K 态射给出的真实 pullback lift，保持原两投影及 K 图。
:::

:::theorem "s2:dm-fibre8:scalar-fibre-connected" (lean := "WP.Geometry.ScalarFibreGeometry.conicScalarZeroIso, WP.Geometry.ScalarFibreGeometry.scalarFibre_connected, WP.Geometry.ScalarFibreGeometry.complexScalarFibre_connected")
将原 T=0 categorical fibre 与同一原 conic 通过实际同构相接；由此并结合非零 P¹ 识别，证明任意 Field K、所有 c 的原 scalar fibre 连通，包括原复数纤维。
:::

:::theorem "s2:dm-fibre8:nonzero-integral-relative-dimension" (lean := "WP.Geometry.ScalarFibreGeometry.nonzero_integral, WP.Geometry.ScalarFibreGeometry.nonzero_relativeDimension_one, WP.Geometry.ScalarFibreGeometry.complexNonzero_relativeDimension_one")
对任意 Field K、c≠0，原非零 categorical fibre 为 integral，且原 q₍c₎ 的 relative smooth dimension 恰为 1；复数情形仍是同一实际 q₍c₎。
:::

本 DMfibre8 范围说明：固定原 XY−TZ² 族 p、原 categorical scalar fibres、同一原 P¹、原 conic 与原 K 结构图。Field K、c≠0 等正常数学条件逐字保留；所有 scalar fibres 连通不自动推出所有 geometric fibres，非零 q₍c₎ 的相对光滑维数不改写为整个 node family smooth或拓扑 Krull 维数。未完成一般 DM、稳定性、genus、ψ／κ／Chern／nef、实际 WP／MAIN；原延期根减少 0。


:::theorem "s2:dm-general24:field-charts" (lean := "WP.Geometry.GeneralFieldFibre.infinityChart_isPullback, WP.Geometry.GeneralFieldFibre.zChart_isPullback, WP.Geometry.GeneralFieldFibre.zChartQuotientIso_inv_ground")
对任意同宇宙域 K、L 和原环同态 ρ 构造同一真实 Fρ 的局部图、tensor action 与两条 pullback square，保原系数及结构投影；不要求 ρ 满射。
:::

:::theorem "s2:dm-general24:global-connected" (lean := "WP.Geometry.GeneralFibreGlobal.fibreIso, WP.Geometry.GeneralFibreGlobal.fibreIso_hom_total, WP.Geometry.GeneralFibreGlobal.fibreIso_hom_ground, WP.Geometry.GeneralFibreGlobal.geometricallyConnected")
同一原 Fρ 与 Jρ 之间构造实际全局同构并证明原 total、ground 两投影相容；随后对全部原域点及域扩张给几何连通。没有另选无关纤维见证。
:::

:::theorem "s2:dm-general24:reduced-overlap" (lean := "WP.Geometry.GeneralFibreReduced.geometricallyReduced, WP.Geometry.GeneralFibreReduced.fieldExtension_reduced, WP.Geometry.GeneralFibreSmooth.laurentIntersection_isPullback")
同一原域点纤维几何约化，所有域扩张后仍约化；原光滑开集上的 Laurent 交图给真实 pullback。这里的局部相对光滑维数没有被说成拓扑 Krull 维数。
:::

:::theorem "s2:dm-general24:marks-normalization" (lean := "WP.Geometry.GeneralMarkedFibre.fieldMark_fibreIso, WP.Geometry.GeneralMarkedFibre.fieldMarks_disjoint, WP.Geometry.GeneralMarkedFibre.fieldMark_preimage_smoothLocus, WP.Geometry.GeneralMarkedFibre.normalizationPoint_node, WP.Geometry.GeneralMarkedFibre.normalizationPoint_one, WP.Geometry.GeneralMarkedFibre.normalizationPoint_infinity")
原四标记与同一实际纤维同构共同相容，disjoint 和 smooth locus 保原开基条件。零纤维正规化仅使用原 Nₗ、原 branch maps 与三个真实特殊点，不声称任意 K 正规化均满足未证基变换。
:::

:::theorem "s2:dm-general24:p1-nonzero-rigidity" (lean := "WP.Geometry.ProjectiveLineRigidity.three_point_rigidity, WP.Geometry.MarkedFibreRigidity.nonzero_four_marks_rigidity")
原 P¹ 的 over-field 普通概形自同构固定三个原点即为恒等；非零标记纤维经真实同构共轭后，固定原四标记的 over-L 自同构也为恒等。
:::

:::theorem "s2:dm-general24:all-field-rigidity" (lean := "WP.Geometry.ZeroMarkedRigidity.conic_four_marks_rigidity, WP.Geometry.ZeroMarkedRigidity.zero_four_marks_rigidity, WP.Geometry.ZeroMarkedRigidity.all_field_four_marks_rigidity")
对任意原 ρ，同一实际 Fρ 的 over-L 普通概形自同构若固定全部原四标记即等于恒等。零纤维两分支运输、原标记相容与非零情形共同闭合；不要求 ρ 满射或参数不等于 1。
:::

本 DMgeneral24 范围说明：仅接入六包完整 24 源，作用于同一原 Fρ、Jρ、两投影及原四标记。任意原 ρ 不要求满射；正常域、开基、非零或 over-L 条件以各条完整正式类型为准。普通概形自同构恒等不等于自同构群概形有限性或无穷小刚性；本批未证明 genus、稳定性、完整 DM、WP/MAIN 或 Stage2 完成。CCHentrance19 与 HYPcore32 仅为操作顺序门禁，不是本批数学父对象。


:::theorem "s2:dm-sheaf7:native-o1" (lean := "WP.Geometry.TwoOpenLineSheaf.sectionsCategoricalKernelIso, WP.Geometry.TwoOpenLineSheaf.lineSheaf_locallyFree, WP.Geometry.ProjectiveLineSheaf.positiveO1_locallyFree, WP.Geometry.ProjectiveLineSheaf.coordinate0_generates, WP.Geometry.ProjectiveLineSheaf.coordinate1_generates, WP.Geometry.ProjectiveLineSheaf.coordinate0_overlap, WP.Geometry.ProjectiveLineSheaf.coordinate1_overlap, WP.Geometry.ProjectiveLineSheaf.dual_tautological_transition")
同一原 Proj P¹ 的原结构层上构造真实匹配 Modules、逐开集 categorical kernel 同构及 rank-one 局部自由；原坐标 (1,u)、(v,1) 真实局部生成并满足 dual-tautological transition。没有独立标准 twist 层的同构、degree 或派生上同调结论。
:::

:::theorem "s2:dm-sheaf7:original-global-functions" (lean := "WP.Geometry.ProjectiveLineSections.globalSectionsEquiv, WP.Geometry.ProjectiveLineSections.globalSectionsEquiv_evaluation, WP.Geometry.NodalConicSections.globalSectionsEquiv, WP.Geometry.NodalConicSections.globalSectionsEquiv_evaluation, WP.Geometry.FieldFibreSections.globalSectionsEquiv, WP.Geometry.FieldFibreSections.fieldMark_evaluation, WP.Geometry.FieldFibreSections.moduleFinite, WP.Geometry.FieldFibreSections.finrank_eq_one")
同一原 P¹、结点 conic 及每个原 Fρ 的 ground constants 给真正 AlgEquiv；原四标记 evaluation 为逆。ρ 任意且可非满射，保全部特征；原 induced L-module 已先证明有限，再给 finrank=1。这不定义 arithmetic genus，也不提供一般 base-change 定理。
:::

本 DMSheaf7 范围仅接入 whole3 native O1 与 whole4 global functions，在同一原 P¹、原结构层、原 Fρ 和 ground maps 上逐条检查完整类型及值。理想化标准 twist、全局 chosen-kernel 层比较、派生 H¹、arithmetic genus、Chern/ψ/κ/nef、base-change、完整 DM/WP/MAIN 与 Stage2 完成仍未主张。RationalTopology25 后的独立 CW Hausdorff correction 只是操作门禁；实际数学父是已接受 DMgeneral24 及其 DM/Node 祖先。


:::theorem "s2:native-derived-h1-12:affine" (lean := "WP.AlgebraicGeometry.AffineH1.principal_restriction_conditions, WP.AlgebraicGeometry.AffineH1.exists_principal_primitive, WP.AlgebraicGeometry.AffineH1.subsingleton_tilde_H1, WP.AlgebraicGeometry.AffineH1.subsingleton_quasicoherent_H1, WP.AlgebraicGeometry.AffineH1.tildeH1_finite")
任意 commutative R 与任意 R-module M 的原 additive tilde sheaf Ext-H¹ 消失；真实 principal restriction、有限 cocycle primitive、native QC 与原 coefficient module 的有限性。零环、空 Spec/空有限 cover 保留。
:::

:::theorem "s2:native-derived-h1-12:p1" (lean := "WP.AlgebraicGeometry.ProjectiveH1.line_native_H1_subsingleton, WP.AlgebraicGeometry.ProjectiveH1.lineH1_finite, WP.AlgebraicGeometry.ProjectiveH1.lineH1_finrank, WP.AlgebraicGeometry.ProjectiveH1.nonzero_field_fibre_native_H1_subsingleton, WP.AlgebraicGeometry.ProjectiveH1.fieldFibreH1_finite, WP.AlgebraicGeometry.ProjectiveH1.fieldFibreH1_finrank")
同一原 P¹ 的真实结构层 Ext-H¹ 消失及原 ground coefficient module 的有限性/finrank0；非零原 Fρ 端点只保留 scalarValue≠0，ρ 不要求满射，所有特征。
:::

:::theorem "s2:native-derived-h1-12:all-field-fibres" (lean := "WP.AlgebraicGeometry.NodalH1.conic_native_H1_subsingleton, WP.AlgebraicGeometry.NodalH1.conicH1_finite, WP.AlgebraicGeometry.NodalH1.conicH1_finrank, WP.AlgebraicGeometry.NodalH1.zero_field_fibre_native_H1_subsingleton, WP.AlgebraicGeometry.NodalH1.all_field_fibre_native_H1_subsingleton, WP.AlgebraicGeometry.NodalH1.all_fieldFibreH1_finite, WP.AlgebraicGeometry.NodalH1.all_fieldFibreH1_finrank")
同一原 C₀ 的真实三图 overlap、逐截面 simultaneous Laurent splitting 和原 Ext-H¹ 消失；原 zeroFibreIso 及零/非零分支闭所有任意域值ρ，保同一 structure morphism/ground H.map action，先Finite后finrank0。
:::

本批仅原Spec tilde/native QC、原P¹、原C₀及原Fρ的Ext-defined degree1 H消失，保真实ground action和Finite后finrank0；不关闭genus、所有高阶、O1/twist H、general base change、normalization sheaf sequence、stable/DM/WP/MAIN。



:::theorem "s2:dm:curve:dim1" (lean := "WP.AlgebraicGeometry.CurveGenus.line_dimension, WP.AlgebraicGeometry.CurveGenus.conic_dimension, WP.AlgebraicGeometry.CurveGenus.fieldFibre_dimension")
同一原 P1、可约节点 C0 和每个原 ρ : K 的一元多项式环 → L 标量纤维的 topologicalKrullDim 等于 1；K、L 为任意特征的 Field，不假设 ρ 满射或纤维光滑。
:::

:::theorem "s2:dm:curve:nativeh0" (lean := "WP.AlgebraicGeometry.CurveGenus.degreeZeroSectionsEquiv, WP.AlgebraicGeometry.CurveGenus.line_degreeZero_finrank, WP.AlgebraicGeometry.CurveGenus.conic_degreeZero_finrank, WP.AlgebraicGeometry.CurveGenus.fieldFibre_degreeZero_finrank")
原结构层的 native H0 与同一原全局截面 Module 的线性识别，以及原 P1、C0、全部 ρ 纤维 H0 的基域维数 1。泛型识别保留其正常 Scheme、Field 和原 q；不把所需标量作用换成新动作。
:::

:::theorem "s2:dm:curve:genus0" (lean := "WP.AlgebraicGeometry.CurveGenus.line_genus_zero, WP.AlgebraicGeometry.CurveGenus.conic_genus_zero, WP.AlgebraicGeometry.CurveGenus.fieldFibre_genus_zero")
采用 Stacks 53.8.1 的 proper 一维、H0=K 且 H1 有限时 genus=dim H1 定义，同一原 P1、C0 和全部原 ρ 标量纤维的 genus=0。泛型二项归一化保留 proper、dim=1、原 constants 双射及 H1 有限的正常定义域；三个实际零结论只需原 K、L、ρ，不附加 Finite 或 wantedDim。不是完整 Euler 特征或高阶消失。
:::

本批仅原 P1、C0 与全部原标量纤维的标准算术亏格零；高阶、family R1、稳定性及 DM/WP 目标仍开放。



:::theorem "s2:dm:conic22:1" (lean := "WP.Geometry.ProjectiveConicO1.embedding_isClosedImmersion, WP.Geometry.ProjectiveConicO1.embedding_base, WP.Geometry.ProjectiveConicO1.embedding_preimage_chart")
同一原 XY−TZ² graded quotient 的 Proj closed embedding、原 B-ground 图和 XYZ chart 原像。通用 graded map 和此 embedding 的 CommRing 范围按完整原类型保留；不要求 domain、field、Nontrivial 或 ring section。
:::

:::theorem "s2:dm:conic22:2" (lean := "WP.Geometry.ProjectiveConicO1.planeO1_locallyFree, WP.Geometry.ProjectiveConicO1.conicO1_locallyFree, WP.Geometry.ProjectiveConicO1.conicCoordinate_generates, WP.Geometry.ProjectiveConicO1.dual_tautologicalFrame_transition, WP.Geometry.ProjectiveConicO1.chartModulePullbackIso")
原 plane/conic 各自独立 positive O1 的匹配模层与局部坐标生成、正号的 dual-frame 相容及原三 chart 同构。层及 conic O1 应用限定 K : Type、CommRing K，含零环；没有把标准 P1 O1 当作 conic O1。
:::

:::theorem "s2:dm:conic22:3" (lean := "WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso_adjunction, WP.Geometry.ThreeChartLineSheaf.isIso_of_scheme_restrictions, WP.Geometry.ThreeChartLineSheaf.pullbackComparison_restrict, WP.Geometry.ThreeChartLineSheaf.pullbackComparison_isIso")
同一实际 open square 的 canonical κ 与 adjunction 限制一致。generic square/locality 保 Scheme.\{u\} 和任意索引 cover；matching three-chart 部分保 Scheme.\{0\} 以及原 transition/cocycle/cover 普通输入，不能换成 desired global IsIso。
:::

:::theorem "s2:dm:conic22:4" (lean := "WP.Geometry.ProjectiveConicO1.o1PullbackComparison_restrict, WP.Geometry.ProjectiveConicO1.o1PullbackComparison_isIso, WP.Geometry.ProjectiveConicO1.o1PullbackComparison_adjunction, WP.Geometry.ProjectiveConicO1.o1Pushforward_coordinate")
单一 coefficient-adjoint α 的限制经原 κ 恰为旧 chartModulePullbackIso，实际 α 为 isomorphism，原 XYZ 通过同一 coefficient map 相容。actual conic 仅原 Type0 CommRing K，包括零环；不是任意 local iso 的事后选择。
:::

:::theorem "s2:dm:conic22:5" (lean := "WP.Geometry.ProjectiveConicO1.coordinateModule_finite_free, WP.Geometry.ProjectiveConicO1.relativeVeryAmple_witness")
原 B³ 坐标 module 实际 finite/free，同一闭嵌入、ground 图、指定 positive pullback 和同一 XYZ 局部生成共同供应具体数据。零环仍保留，不作 numeric rank=3 或 stock ample predicate、dualizing/logcanonical/stability 的声明。
:::

:::theorem "s2:dm:conic22:6" (lean := "WP.Geometry.OriginalMarkedCartier.markedIdealNegativeQuadraticIso, WP.Geometry.OriginalMarkedCartier.actualMarkedDivisorFieldFibreIso")
四个原标记在同一U=D(T−1)族上的真实评价kernel、ideal sheaf与negativeQuadraticTwist；任意u fields、任意ρ仅ρ(T)≠1，保节点与任意特征。
:::

:::theorem "s2:dm:conic22:7" (lean := "WP.Geometry.MarkedKernelBaseChange.canonicalBeta_isIso, WP.Geometry.MarkedKernelBaseChange.actualFieldNegativeQuadraticIso")
同Family U和同GeneralMarkedFibre.toMarkedFamily ρ；原唯一canonicalBeta的全局比较及局部限制，不能另选同名局部iso。
:::

:::theorem "s2:dm:conic22:8" (lean := "WP.Geometry.ConicNativeExt.nativeAtlasExtIso, WP.Geometry.ConicNativeExt.actualFibreNativeExtIso")
同一原Family U上的实际stock ModuleCat Ext¹、原oriented differential frames与节点/任意特征的正常ρ；不把局部范围升成一般global derived Ext或ω。
:::

:::theorem "s2:dm:conic22:9" (lean := "WP.Geometry.NativeExtWhole.actualFibreNativeExtIso_hom_eq_resolution, WP.Geometry.NativeExtWhole.nativeAtlasOverlapIso_whole_commutes, WP.Geometry.NativeExtWhole.actualNativeTripleWholeHom")
保原whole overlap/fibre箭头、κ、reverse/triple；终版抽象coherence proof证明实际whole-Hom，而非只在frame上取值。无W=ω、logExt、Serre、nef/DM/WP主张。
:::

Three exact roots: original conic positive Type0 CommRing including zero ring; same U marked/native arbitrary-universe fields and same normal rho; omega/logExt/Serre/nef/DM/WP remain open.



:::theorem "s2:dm:hom7:1" (lean := "WP.Geometry.ModuleHomSheaf.homSheaf, WP.Geometry.ModuleHomSheaf.evaluation, WP.Geometry.ModuleHomSheaf.Restriction.restrictionIso, WP.Geometry.ModuleHomSheaf.Pullback.comparison")
The original all-universe O-linear Hom sheaf, evaluation, genuine open restriction and canonical pullback comparison retain their full ordinary module and scheme hypotheses.
:::

:::theorem "s2:dm:hom7:2" (lean := "WP.Geometry.ModuleHomSheaf.UnitPullback.comparison_unit_isIso, WP.Geometry.ModuleHomSheaf.LineFrame.comparison_frame_square, WP.Geometry.ModuleHomSheaf.LineFrame.comparison_isIso_of_unit_frames")
The canonical comparison is invertible under the original genuine local unit-frame cover; its frame and restriction squares remain whole original maps, without an assumed IsIso conclusion.
:::

:::theorem "s2:dm:hom7:3" (lean := "WP.Geometry.OriginalExtAmbientTwist.ambientDualToPositiveHomIso, WP.Geometry.OriginalExtAmbientTwist.nativeAmbientDualIso, WP.Geometry.OriginalExtAmbientTwist.nativeAmbientDualIso_native_beta, WP.Geometry.OriginalExtAmbientTwist.ambientNativeOverlap_whole_commutes, WP.Geometry.OriginalExtAmbientTwist.ambient_ratio_pullback")
On the original actual family and ambient embedding, Hom of the actual ambient negative line with the structure sheaf identifies with the positive twist and agrees with the original native whole beta/overlap maps.
:::

All original scheme/module universes, O-linear structures and genuine local unit frames/cover hypotheses remain exact. The actual positive ambient endpoint retains its original Type0 and field domain. No added smoothness, nonzero or surjective rho hypothesis, and no marked ideal/omega/Serre interface is supplied. Proved scope: generic Hom core/restriction/canonical comparison, rank-one comparison IsIso under genuine local frames and the actual ambient dual/native whole-map identification. Marked I-Hom/logExt/same-rho positive bridge, omega/Serre/derived DM/WP and MAIN remain open.


NativeLogResidue13
:::theorem "S2-DM-NATIVE13-MARKED-WHOLE" (lean := "WP.Geometry.OriginalMarkedLogExt.positiveLogIso_generator_evaluation, WP.Geometry.OriginalMarkedLogExt.fieldPositiveLogIso, WP.Geometry.OriginalMarkedNativeWhole.HomFrameTransport.comparisonTransport_whole, WP.Geometry.OriginalMarkedNativeWhole.fieldLogComparison_wholeSquare")
保同原I/P/W、pullback Hom与positive log generator，按原canonical-open restriction识别完整comparison square。general scheme universe与实际Type0 field/非满rho及原正常条件逐完整类型保留。
:::

:::theorem "S2-DM-NATIVE13-NATIVE-ATLAS" (lean := "WP.Geometry.OriginalMarkedNativeNormalization.familyNativeLogAtlasIso_eq_normalized, WP.Geometry.OriginalMarkedNativeNormalization.familyPositiveLog_nativeWhole, WP.Geometry.OriginalMarkedNativeNormalization.fieldPositiveLog_nativeStockResolution_whole")
同原family与field数据中的实际native atlas normalization、正log comparison和stock resolution保持whole函数与图式；field scalar≠1等原正常前提保留，不推出family gluing。
:::

:::theorem "S2-DM-NATIVE13-NODE-RESIDUE-KERNEL" (lean := "WP.Geometry.NodalExtRosenlicht.actualWNodeRosenlichtIso_hom_eq_resolution, WP.Geometry.ActualNodeResidueKernel.fieldBalancedKernelIso, WP.Geometry.ActualNodeResidueKernel.actualWNodeKernelIso_triangle, WP.Geometry.ActualNodeResidueKernel.actualWNodeKernelIso_resolution")
原scalar=0节点内部供away-one，任意特征含2；actual W的Rosenlicht residue balance、真实kernel iso、projection triangles与stock resolutions作用于同rho与原数据。
:::

:::theorem "S2-DM-NATIVE13-NORMALIZATION-POLE" (lean := "WP.Geometry.NormalizationPoleGeometry.fieldWKernelGeometryIso, WP.Geometry.NormalizationPoleGeometry.fieldWKernelGeometryIso_resolution, WP.Geometry.NormalizationPoleGeometry.fieldLogPairGenerator_matches_stock")
同原N\_A/N的实际normalization branch ideal-Hom/pole/residue几何推前与W-kernel iso、原stock generator和resolution图式；guarded整值依原fieldWKernelGeometryIso\_eq及其真实current-owned proof Kernel，不强展irreducible。
:::

NativeLogResidue13保原六scope正常域、完整原Π和wholeEq、同I/P/W/N\_A/N/rho/beta/kappa/stock chi及真实branch/residue/kernel图式。Rosenlicht/kernel不称derived dualizing omega或Serre trace；family gluing、DM交数、nef、WP与主论文根仍OPEN。两项baseline只有source facts，不授CI stop。

:::theorem "dm41-global-stable" (lean := "WP.Geometry.GlobalFourMarked.sectionMap_disjoint, WP.Geometry.GlobalStability.globalStable, WP.Geometry.GlobalStability.changedField_componentStable")
同一P1上的实际全局四sections、全几何纤维nodal与稳定性，保原域及任意scheme基变换条件。
:::

:::theorem "dm41-function-restriction" (lean := "WP.AlgebraicGeometry.UniversalSmoothing.NodeLaurent.coordinate_jointly_injective, WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps.laurentIntersection_isPullback, WP.AlgebraicGeometry.UniversalCohomology.centralRestriction_chart")
真实parameter normal form、三图基变换与Laurent categorical交；UC仅原49行Restriction选段。
:::

:::theorem "dm41-conormal-atlas" (lean := "WP.Geometry.GlobalConormal.psiLocalGenerators, WP.Geometry.GlobalConormal.psiCandidate_locallyFree, WP.Geometry.GlobalConormal.BaseChange.changedPsiComparison_isIso")
原singleIdeal/psiCandidate的rank1局部生成元与任意单g comparison等同构；真实cotangent/全迭代相容仍待证明。
:::

:::theorem "dm41-matching-labels" (lean := "WP.Geometry.IntrinsicConormalMatching.Coherence.reciprocal_matching_table, WP.Geometry.GlobalBoundary.partitions_pairwise, WP.Geometry.GlobalBoundary.normalization_specialSet_exact")
同一原global family/conormal上的matching单位表及三个实际边界纤维的label分区与normalization特殊点。
:::

14原scope：602完整Π、190原whole/constructor与6原specialized规格均保留。190包含4独立值、181 rfl全Eq、4已证全Eq和1原IsClosedImmersion class-property；不等于798 owned或全190 rfl。O1、真Omega、fine、全g-nef、WP及MAIN仍OPEN。

{blueprint_graph}
