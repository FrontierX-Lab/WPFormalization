import WPFormalization.Topology.ActualNaturalChainMetric
import WPFormalization.Topology.StableCutDataIsoClasses
import WPFormalization.Geometry.ActualCompleteGeometricPrimitiveCount
import WPFormalization.Geometry.ActualCompactConvexBorderedGeometry
import WPFormalization.Geometry.ActualFiniteCutOriginalDoubling
import WPFormalization.Geometry.ActualCoreOrientationRay
import WPFormalization.Geometry.ActualSurfaceAnalyticFiniteCWCommonRealization
import WPFormalization.Geometry.ActualCoreRationalH0
import WPFormalization.Geometry.ActualCoreRelativeAcyclic
import WPFormalization.Geometry.ActualCoreAmbientAnalyticInclusion
import WPFormalization.Geometry.ActualCoreRelativeTwoCell
import WPFormalization.Geometry.ActualCuspFrontierCW
import WPFormalization.Geometry.ActualSurfaceFiniteCWType
import WPFormalization.Geometry.ActualFiniteCutMixedCoreFrontier
import WPFormalization.Geometry.ActualFiniteCutCuspAreaDecomposition
import WPFormalization.Geometry.ActualIdealCycleBoundaryCircle
import WPFormalization.Geometry.ActualFiniteVertexHolonomy
import VersoBlueprint
import WPFormalization.Geometry.SemiIdealQuotientArea
import WPFormalization.Geometry.ActualPrimitiveCount
import WPFormalization.Geometry.HyperbolicCompactPrimitiveGeometry
import WPFormalization.Geometry.ActualOrbitBallArea
open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-HYP-ORBIT · Actual upper-half-plane quotients" =>

This project constructs a concrete local object foundation for S2-OBJ-HYP.
The precise delivered target is S2-HYP-ORBIT. Finite-area surfaces, marked cusps,
boundary geometry, moduli and the paper's full curve interface remain separate obligations.

:::definition "s2:hyp:orbit" (lean := "WP.Geometry.HyperbolicModel.OrbitSurface, WP.Geometry.HyperbolicModel.OrbitSurface.projection, WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff")
The surface carrier is the actual orbit quotient of the Poincare upper half-plane by a subgroup
of SL(2,R). Equality of projected representatives is exactly the existence of a subgroup translate.
The measurable structure is the Borel sigma algebra of the quotient topology.
:::

:::theorem "s2:hyp:action" (lean := "WP.Geometry.HyperbolicModel.OrbitSurface.isometry_action, WP.Geometry.HyperbolicModel.OrbitSurface.measurePreserving_action, WP.Geometry.HyperbolicModel.OrbitSurface.neg_one_not_mem")
The same action preserves the actual hyperbolic metric and upper-half-plane area measure.
A free SL(2,R) subgroup action excludes minus the identity; no general PSL(2,R) comparison
or finite-area hypothesis has been supplied by this construction.
:::

:::theorem "s2:hyp:covering" (lean := "WP.Geometry.HyperbolicModel.OrbitSurface.isOpenQuotientMap_projection, WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection, WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap") (uses := "s2:hyp:orbit, s2:hyp:action")
The projection is an open quotient and is measurable for the Borel structures.
For discrete free actions it is a covering; complex charts are constructed from this covering.
Discreteness also gives Hausdorffness. Local compactness and second countability are inherited.
:::

:::theorem "s2:hyp:descent" (lean := "WP.Geometry.HyperbolicModel.OrbitSurface.descend, WP.Geometry.HyperbolicModel.OrbitSurface.continuous_descend, WP.Geometry.HyperbolicModel.OrbitSurface.descend_unique") (uses := "s2:hyp:orbit")
Invariant continuous functions descend uniquely to this same quotient. This fixes the
representative compatibility needed by later geometry.
:::

:::theorem "s2:hyp:metric" (lean := "WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection, WP.Geometry.HyperbolicModel.OrbitSurface.exists_dist_projection_eq, WP.Geometry.HyperbolicModel.OrbitSurface.image_closedBall_projection") (uses := "s2:hyp:orbit, s2:hyp:action, s2:hyp:covering")
For a discrete subgroup, the same orbit surface carries the distance
min over gamma of d(z, gamma w). The minimum is attained, and closed balls are exactly
images of upstairs closed balls. The metric has the original quotient topology and Borel
structure, and is proper and complete. Freeness is not needed for these statements.
:::

:::theorem "s2:hyp:local-isometry" (lean := "WP.Geometry.HyperbolicModel.OrbitSurface.exists_ball_projection_isometry") (uses := "s2:hyp:metric")
For a discrete free action, every upstairs point has a ball on which the actual quotient
projection is an isometry. Finite area, the effective PSL action and WP moduli remain separate work.
:::

:::theorem "s2:hyp:fundamental-domain" (lean := "WP.Geometry.HyperbolicModel.OrbitSurface.exists_measurable_transversal, WP.Geometry.HyperbolicModel.OrbitSurface.fundamentalDomain_existsUnique, WP.Geometry.HyperbolicModel.OrbitSurface.isFundamentalDomain") (uses := "s2:hyp:local-isometry")
A countable cover of injective projection pieces gives a Borel transversal by choosing the
first sheet above each quotient point. Every orbit has exactly one translating group element
in this domain. No fundamental-domain existence premise is added.
:::

:::theorem "s2:hyp:area" (lean := "WP.Geometry.HyperbolicModel.OrbitSurface.area, WP.Geometry.HyperbolicModel.OrbitSurface.area_eq_map_restrict, WP.Geometry.HyperbolicModel.OrbitSurface.area_image, WP.Geometry.HyperbolicModel.OrbitSurface.exists_ball_projection_isometry_measurePreserving") (uses := "s2:hyp:fundamental-domain, s2:hyp:metric")
Restricting the actual upstairs hyperbolic area to the constructed domain and pushing forward
gives an intrinsic locally finite area on the same orbit surface. It is independent of the
domain, and every injective Borel piece preserves area. Small balls simultaneously preserve
metric and area. This is surface area, without a claim of finite total area or WP moduli measure.
:::

:::theorem "s2:hyp:analytic" (lean := "WP.Geometry.HyperbolicModel.OrbitSurface.chartAt_eq_localInverse, WP.Geometry.HyperbolicModel.OrbitSurface.analytic_liftedChart_transition, WP.Geometry.HyperbolicModel.OrbitSurface.analytic_projection, WP.Geometry.HyperbolicModel.OrbitSurface.analyticOn_localInverse") (uses := "s2:hyp:covering, s2:hyp:area")
The original covering atlas on this same quotient is complex analytic. Its chart changes
are actual local Mobius transformations; the projection and covering local inverses are
analytic. Real analytic and smooth structures use the same charts, topology, metric and area.
:::

:::theorem "s2:hyp:axis" (lean := "WP.Geometry.HyperbolicModel.Axial.translationLength, WP.Geometry.HyperbolicModel.Axial.translationLength_diagonal, WP.Geometry.HyperbolicModel.Axial.Quotient.eVariationOn_axis") (uses := "s2:hyp:metric, s2:hyp:local-isometry")
Translation length is the infimum of actual Poincare displacements. The actual vertical
exponential axis is isometric, with diagonal displacement equal to the absolute value of
the parameter. On the same discrete free orbit surface, projected-axis variation is
proved from genuine local projection isometries. Nontrivial closed traversals use positive periods.
:::

:::theorem "s2:hyp:classification" (lean := "WP.Geometry.HyperbolicModel.Axial.Classification.hyperbolicAxis, WP.Geometry.HyperbolicModel.Axial.Classification.isometry_hyperbolicAxis, WP.Geometry.HyperbolicModel.Axial.Classification.hyperbolicAxis_translates, WP.Geometry.HyperbolicModel.Axial.Classification.translationLength_eq_traceLength") (uses := "s2:hyp:axis")
Every actual SL2 matrix with absolute trace greater than two has a constructed isometric
axis, including negative trace via the central sign. Its positive translation length is
the actual trace length. This supplies neither a full PSL presentation nor a short spectrum.
:::

:::theorem "s2:hyp:axis-unique" (lean := "WP.Geometry.HyperbolicModel.Axial.Uniqueness.period_eq_translationLength, WP.Geometry.HyperbolicModel.Axial.Uniqueness.hyperbolic_minimum_iff, WP.Geometry.HyperbolicModel.Axial.Uniqueness.axis_eq_shift") (uses := "s2:hyp:classification")
Iteration and the Archimedean property identify every positive isometric axis period with
the actual minimum displacement. For a hyperbolic matrix the minimum locus is exactly
its constructed axis, and every positive-oriented axis differs only by a parameter shift.
No compactness or finite-area premise is added.
:::

:::theorem "s2:hyp:primitive-axis" (lean := "WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.DeckGroup, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.deckEquiv, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.projection_eq_iff_deck, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.primitiveAxis, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.primitiveAxis_period_compatible, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.primitiveAxis_projected_trace_compatible") (uses := "s2:hyp:axis-unique, s2:hyp:orbit")
The deck group is the literal image of the same free SL action in actual isometries.
It has exactly the original projection fibers. A primitive hyperbolic element constructs
the original PrimitiveAxis record with proved geometric fields. Original conjugate-or-inverse
period compatibility is unconditional for represented axes; projected-trace compatibility
retains the explicit hyperbolic representative premise. Full PrimitiveGeometry remains open.
:::

:::theorem "s2:hyp:based-pi1" (lean := "WP.Geometry.HyperbolicModel.Loops.fundamentalGroupEquiv, WP.Geometry.HyperbolicModel.Loops.deck_conjugate_of_change_lift, WP.Geometry.HyperbolicModel.Loops.fundamentalGroupEquiv_projectedLoop, WP.Geometry.HyperbolicModel.Loops.projectedLoop_primitive_iff") (uses := "s2:hyp:covering")
The actual covering and contractible upper half plane identify the based fundamental group
with the opposite of the original discrete free subgroup. Actual lifted paths give their
deck elements; changing lifts conjugates them. Powers and the nonpower primitive predicate
correspond in both directions. Free homotopy classification is still separate.
:::

:::theorem "s2:hyp:axis-loop" (lean := "WP.Geometry.HyperbolicModel.Loops.axisLoop, WP.Geometry.HyperbolicModel.Loops.axisLoop_monodromy, WP.Geometry.HyperbolicModel.Loops.axisLoop_reverse_monodromy, WP.Geometry.HyperbolicModel.Loops.eVariationOn_axisLoop, WP.Geometry.HyperbolicModel.Loops.axisLoop_length_eq_translationLength") (uses := "s2:hyp:classification, s2:hyp:based-pi1")
The actual projected hyperbolic axis path is a closed loop with its genuine monodromy.
Reversal gives the inverse element, and actual metric variation equals translation length.
Actual minimal quotient periods are supplied by the primitive-period construction below; the complete primitive short-spectrum catalog remains open.
:::



:::theorem "s2:hyp:primitive-period" (lean := "WP.Geometry.HyperbolicModel.Axial.AxisClassification.hyperbolic_of_positive_axis, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.representedAxis_hyperbolic, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.primitiveAxis_projected_trace_compatible_unconditional, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.representedAxis_period_eq_traceLength, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.primitiveAxis_period_isLeast, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.primitiveAxis_periodic_iff, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.primitiveAxis_eVariationOn, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.Primitive, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.class_eq_iff, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.length_classOf_eq_traceLength, WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.trace_classOf") (uses := "s2:hyp:primitive-axis")
The original positive-period isometric axes force trace hyperbolicity. The actual deck-image conjugacy-or-inverse quotient is constructed from the original raw axes. Their original period is the least positive period of the same projected parametrized curve; every real period is an integer multiple and actual quotient-metric variation gives traversal length. Freeness and discreteness are retained where required. This does not construct the full primitive/short-spectrum interface.
:::

:::theorem "s2:hyp:free-geodesics" (lean := "WP.Geometry.HyperbolicModel.FreeLoops.exists_deck_lift, WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop_length_minimal, WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop_unorientedFreelyHomotopic_iff, WP.Geometry.HyperbolicModel.FreeLoops.freelyHomotopic_primitiveLoop_of_lift") (uses := "s2:hyp:primitive-period, s2:hyp:based-pi1")
Every original continuous closed loop has a genuine covering lift and an original deck endpoint. Actual primitive axis loops minimize ENNReal variation over all unoriented free representatives, and their free classes agree exactly with the original deck conjugacy-or-inverse classes. Explicit straightening retains actual primitive and hyperbolic endpoint hypotheses; Simple implying primitive is proved by the construction below; simplicity of the resulting geodesic trace remains open.
:::

:::theorem "s2:hyp:positive-hyperbolic" (lean := "WP.Geometry.HyperbolicModel.FreeLoops.exists_arbitrarily_short_loop_of_abs_trace_eq_two, WP.Geometry.HyperbolicModel.FreeLoops.positiveHomotopyLength_iff_hyperbolic, WP.Geometry.HyperbolicModel.FreeLoops.exists_hyperbolic_deck_lift_of_positiveHomotopyLength") (uses := "s2:hyp:free-geodesics")
The literal original PositiveHomotopyLength is equivalent to hyperbolicity of every genuine deck endpoint. Trace-boundary classes, including both central signs, have explicitly constructed freely homotopic loops of arbitrarily small actual metric variation. The theorem does not assume Simple, finite variation, finite area or primitivity and is supplemented below by the proof that Simple implies nonpower primitivity.
:::



:::theorem "s2:hyp:simple-primitive" (lean := "WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots.exists_primitive_root, WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots.exists_primitive_root_with_centralizer, WP.Topology.SimpleLoopPrimitive.simple_essential_primitive, WP.Topology.SimpleLoopPrimitive.simple_essential_primitive_of_homeomorph, WP.Geometry.HyperbolicModel.FreeLoops.primitive_of_simple_hyperbolic_lift, WP.Geometry.HyperbolicModel.FreeLoops.primitive_of_simple_positiveHomotopyLength, WP.Geometry.HyperbolicModel.FreeLoops.exists_primitive_representative_of_simple_positive, WP.Geometry.HyperbolicModel.FreeLoops.exists_primitive_class_of_simple_positive") (uses := "s2:hyp:positive-hyperbolic, s2:jordan:punctured-disk")
On the unchanged discrete free SL quotient, original Simple and PositiveHomotopyLength imply actual nonpower primitive deck endpoints. The resulting original axis class has an actual freely homotopic representative with exact variation length and minimality against all continuous competitors. The cyclic quotient and punctured-plane primitive theorem are proved, not assumed. Simplicity or disjointness of the resulting geodesic traces and the complete geometric interfaces remain open.
:::

:::theorem "s2:hyp:periodic-lift" (lean := "WP.Topology.PeriodicPathLift.periodicFun_on_cell, WP.Topology.PeriodicPathLift.continuous_periodicFun, WP.Topology.PeriodicPathLift.periodicExtension, WP.Topology.PeriodicPathLift.periodicExtension_on_unit, WP.Topology.PeriodicPathLift.periodicExtension_add_int, WP.Topology.PeriodicPathLift.periodicExtension_injective_of_simple, WP.Topology.PeriodicPathLift.periodicExtension_original_trace, WP.Topology.PeriodicPathLift.periodicExtensions_disjoint_of_original_traces") (uses := "s2:hyp:based-pi1")
The actual floor/fraction formula extends compatible unit paths continuously and equivariantly to the real line. Original traces and disjointness are preserved. Injectivity uses the literal half-open Simple condition and explicit absence of nonzero-power fixed points. Hyperbolic instantiation and ideal-endpoint compactification of arbitrary loop lifts are separate tasks.
:::

:::theorem "s2:hyp:ideal-boundary" (lean := "WP.Geometry.HyperbolicBoundary.cayleyHomeomorph, WP.Geometry.HyperbolicBoundary.compactifiedAxis_injective, WP.Geometry.HyperbolicBoundary.axisCurve_endpoints_distinct, WP.Geometry.HyperbolicBoundary.axisCurve_norm_eq_one_of_endpoint, WP.Geometry.HyperbolicBoundary.axisCurve_interior_range, WP.Geometry.HyperbolicBoundary.alternate_or_diameter_of_axisCurve_im_zero, WP.Geometry.HyperbolicBoundary.cayley_tendsto_of_im_atTop, WP.Geometry.HyperbolicBoundary.cayley_tendsto_of_coe_zero") (uses := "s2:hyp:axis")
The actual Cayley map is a homeomorphism onto the open unit disk. Every SL-translated original axis has a continuous injective closed-disk compactification, exactly its original interior range and distinct circle endpoints. Intersection with the normalized diameter gives alternating endpoints or the same-axis exception. Filter endpoint limits retain their genuine height/coercion hypotheses. This does not compactify arbitrary periodic loop lifts.
:::

:::theorem "s2:r7:hyp-simple-disjoint" (lean := "WP.Geometry.HyperbolicModel.FreeLoops.exists_simple_primitive_geodesic_of_simple_positive, WP.Geometry.HyperbolicModel.FreeLoops.primitiveAxis_simple_representative, WP.Geometry.HyperbolicModel.FreeLoops.primitiveClass_simple_representative, WP.Geometry.HyperbolicModel.FreeLoops.primitiveAxis_disjoint_representatives, WP.Geometry.HyperbolicModel.FreeLoops.primitiveClass_disjoint_representatives, WP.Geometry.HyperbolicModel.FreeLoops.primitiveClass_traces_disjoint_of_ne")
在原离散且作用自由的 SL₂(ℝ) 子群与同一 OrbitSurface 上，将真实连续原 loop 的等变整线 lift 紧化到真实 Cayley 闭圆盘，保留全部原轨迹、理想端点和半开 Simple。用真实 crosscut 相交与同轴例外，证明原 simple 正同伦长度环有实际 simple primitive 测地代表；同一原自由同伦类的 primitive 轴代表均 simple。原 disjoint simple 环所代表的 primitive 测地类相同或其实际 projected traces disjoint；不同类时得原代表轨迹 disjoint。所有类、长度、轨迹及同伦均保持原定义。

不构造任意有限面积纸面曲面的完整 BorderedGeometry/PrimitiveGeometry/LoopStraighteningClassics，不借此关闭原 HYP 共同实现；短谱和有限面积另列。
:::


:::theorem "s2:r7:hyp-local-disk-area" (lean := "WP.Geometry.HyperbolicArea.volume_ball, WP.Geometry.HyperbolicModel.OrbitSurface.area_ball_of_displacement, WP.Geometry.HyperbolicModel.OrbitSurface.area_ball_of_thick_displacement, WP.External.HyperbolicPacking.QuotientSurface.embedded_disk_area, WP.External.HyperbolicPacking.collars_measurable")
对每个实际上半平面中心及 r≥0，以原 Poincare volume 证明 ball 面积为 ofReal(2π(cosh r−1))，包含 r=0。对同一真实 OrbitSurface，在显式 deck displacement 下证明 projection 对该球 injective、其实际商球等于投影且实际 quotient area 满足同公式。对输入原 QuotientSurface 且 complete domain=univ，证明其原 Thick p 与 0≤r≤epsilon 下 embedded\_disk\_area 原字段；证明任意输入原 PrimitiveGeometry 的实际 coreCollar 开且可测。这些是原对象上的具体局部面积与传递定理。

原 S 与 C 只是相应通用传递定理明确输入；同一实际商面积部分另有无此接口输入的结论。未实现全部 PackingClassics、ambient collar area、collar embedding/disjointness、薄区分类或 genus 面积。
:::


:::theorem "s2:r7:hyp-cyclic-collar-area" (lean := "WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates.area_cyclicTube, WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates.area_standard_cyclicTube")
对任意实际 SL₂(ℝ) 双曲元素 A（abs trace>2，允许正负 trace），内部证明 zpowers A 的继承拓扑离散与实际上半平面作用自由。对原 OrbitSurface(zpowers A)，用真实双曲 infDist 定义 projected axis 的宽 w 管，证明真实 quotient area 等于 ofReal(2\*translationLength A\*sinh w)，所有实 w 包括非正空管；原标准宽度取值亦满足公式。面积来自原 Poincare Jacobian 和真实半开 fundamental strip 的投影唯一性，非替换测度。

只关于实际 cyclic cover；未证明该管嵌入任意 ambient surface、等于原 ambient coreCollar 或不同 collars disjoint，因此不关闭原 collar\_area/完整 PackingClassics。
:::


:::theorem "s2:r7:hyp-local-short-spectrum" (lean := "WP.Geometry.HyperbolicModel.FreeLoops.finite_short_classes_meeting_ball, WP.Geometry.HyperbolicModel.FreeLoops.finite_short_classes_meeting_bounded, WP.Geometry.HyperbolicModel.FreeLoops.finite_short_classes_meeting_compact, WP.Geometry.HyperbolicModel.FreeLoops.localShortClasses, WP.Geometry.HyperbolicModel.FreeLoops.mem_localShortClasses")
对原离散自由 SL 商、任意实 L 和原 OrbitSurface 中有界或紧集 K，证明所有长度≤L且实际 projected primitive trace 经过 K 的原 unoriented primitive 类有限，并构造具有精确 membership iff 的真实 Finset。包括非 simple 的原 primitive 类、空 K 和 L≤0。通过真实轴共轭及 deck displacement≤L+2R 把每个类注入实际有限 bounded-deck 集，不假设任何短谱有限或有限标签模型。

K 的 bounded/compact 明确保留；非紧有限面积或 cusped 曲面的全部短谱尚需 compact-core/thin-end 控制。本子目标不作全局有限谱或 full PrimitiveGeometry 结论。
:::


:::theorem "s2:r7:hyp-actual-quotient-surface" (lean := "WP.Geometry.HyperbolicModel.ActualSurface.finite_bounded_deck_image, WP.Geometry.HyperbolicModel.ActualSurface.quotient_distance_deck_image, WP.Geometry.HyperbolicModel.ActualSurface.quotientSurface")
对离散且实际上半平面作用自由的 SL₂(ℝ) 子群 Γ，在原 OrbitSurface.area Γ univ≠top 的正常有限面积假设下构造原 QuotientSurface。其 Point、metric、Borel、project、area 和实际 DeckGroup 全部为已经构造的同一原对象，lift domain=univ；验证全部字段，包括实际 fundamental-domain 面积、deck fibers、sInf distance、proper orbit finiteness 和局部所有可测片的面积保持。没有把各字段或另一个几何接口作为假设。

正常有限实际面积是明确前提；不构造每个论文 genus/marked 曲面的有限余体积 SL presentation、不作 PSL/SL 自动识别、无边界域也不等于全部 bordered 曲面。原宽泛对象共同实现仍 open。
:::


:::theorem "s2:r7:hyp-compact-primitive-geometry" (lean := "WP.Geometry.HyperbolicModel.ActualSurface.area_finite_of_compact, WP.Geometry.HyperbolicModel.ActualSurface.compactQuotientSurface, WP.Geometry.HyperbolicModel.ActualSurface.primitiveGeometryOfCompactSurface, WP.Geometry.HyperbolicModel.ActualSurface.compact_mem_short, WP.Geometry.HyperbolicModel.FreeLoops.finite_short_classes_of_compact_surface, WP.Geometry.HyperbolicModel.FreeLoops.shortClassesOfCompactSurface, WP.Geometry.HyperbolicModel.FreeLoops.mem_shortClassesOfCompactSurface")
对同一离散自由 SL 商再假设 CompactSpace(OrbitSurface Γ)，由真实局部有限面积推得有限总面积，构造同一 compactQuotientSurface 及原 PrimitiveGeometry 的全部字段。类是原所有 raw primitive 轴的共轭或反向 quotient，trace/positive period 使用原对象；全局 short Finset 精确包含且仅包含全部 length≤L 类，不附加 Simple 条件，所有实 L 包含非正空谱。

明确仅 compact actual orbit surface；不能从 finite-area/cusped 推 compact，不能据此关闭论文一般非紧有限面积 PrimitiveGeometry/BorderedGeometry 或所有共同实现。
:::


:::theorem "s2:r7:hyp-normalized-collar" (lean := "WP.Geometry.HyperbolicCollar.standard_width_add_le_of_trace, WP.Geometry.HyperbolicCollar.standard_width_sum_le_axis_distance, WP.Geometry.HyperbolicCollar.upper_entry_zero_of_signed_diagonal_mem, WP.Geometry.HyperbolicCollar.normalized_standard_tubes_disjoint")
对真实 endpointFrame(0<x<y) 与正平移长度，在明确的两条 translated-axis disjointness 假设及实际乘积的 trace 分支条件下，证明端点比值和真实两轴距离的 collar-width-sum 下界，再由实际 infDist 证明两开管 disjoint。离散实际 SL 群内的 signed diagonal 与 triangular 元素满足真实 stabilizer 刚性，保留 parabolic 等号分支；用近似距离见证，不假设距离取到。

规范化坐标、原两条 translated-axis disjointness 和实际群成员条件明确保留；不把它们当作从原 Simple/free homotopy 已推出，不包含 arbitrary ambient collar embedding/disjointness、面积或薄区分类。
:::


:::theorem "s2:r7:hyp-finite-area-thick" (lean := "WP.Geometry.HyperbolicModel.ActualSurface.thick_projection_iff, WP.Geometry.HyperbolicModel.ActualSurface.isClosed_thick, WP.Geometry.HyperbolicModel.ActualSurface.isCompact_thick, WP.Geometry.HyperbolicModel.ActualSurface.finite_short_classes_meeting_thick, WP.Geometry.HyperbolicModel.ActualSurface.mem_shortClassesMeetingThick")
在原离散自由 SL 商及其有限实际面积前提下，保留原固定 epsilon=1/4，证明原所有 lift 定义的 Thick 为闭集，由真实 embedded disk area 构造定量有限网并证明 bounded/compact，网点数界保留 ceil(area/diskArea(epsilon/4))。由实际紧性证明全部原 primitive 类中 length≤L且 trace 经过 Thick 的类有限，并给精确 membership iff 的 Finset；不假设 ambient compactness。

正常 finite actual area、离散自由作用和 原固定 epsilon=1/4 保留；只覆盖经过 Thick 的类，不提供全非紧 short spectrum、thin classification 或完整 PackingClassics。
:::


:::theorem "s2:r7:hyp-margulis-half" (lean := "WP.Geometry.HyperbolicMargulis.commute_of_small_displacement, WP.Geometry.HyperbolicMargulis.deck_commute_of_lt_two_epsilon, WP.Geometry.HyperbolicMargulis.small_mover_closure_commutative")
对原离散且实际上半平面作用自由的 SL₂(ℝ) 子群，在任意真实点 z，任意两个群元素都将 z 移动严格小于1/2时证明它们交换；给原2epsilon范围的准确 wrapper，并证明全部这样的 small movers 的真实 Subgroup.closure 交换。包含 hyperbolic、parabolic、identity、正负 trace，内部构造真实共轭群与基点 frame，不要求 compact 或 finite area。

只实际 discrete free SL 群与严格阈值；不提供 PSL/SL presentation、thin-component 分类或 full PrimitiveGeometry。共享 ConjugatedSLGroup 按 Margulis 独审精确源纳入，其他 ambient-collar 源排除。
:::


:::theorem "s2:r9:hyp-actual-standard-collars" (lean := "WP.Geometry.HyperbolicCollar.exists_standard_collar_of_simple_positive, WP.Geometry.HyperbolicCollar.primitiveAxis_standard_collar_area, WP.Geometry.HyperbolicCollar.primitiveClass_standard_collars_disjoint_of_representatives")
在同一离散自由SL(2,ℝ)实际商上，由原ClosedLoop.Simple与PositiveHomotopyLength自动取得hyperbolic/primitive lift，证明实际cyclicTube限制包含映射是到原ambient metric tube的open embedding，原OrbitSurface.area恰为ofReal(2L/sinh(L/2))。对原PrimitiveAxis保留原period/trace面积公式；对不同原无向Classes、真实Simple UFH代表且代表迹不交，推出其实际ambient标准collars不交，不增加三条noncrossing字段。

保留原Simple/positive-homotopy-length及distinct/representative-disjointness条件；同类collar不与自身不交。此子目标不单独宣称原所有短核均simple或完整Packing，后者由另一个同对象目标覆盖。
:::


:::theorem "s2:r9:hyp-actual-thin-axes" (lean := "WP.Geometry.HyperbolicThin.raw_short_primitiveLoop_simple_original, WP.Geometry.HyperbolicThin.short_classes_traces_disjoint, WP.Geometry.HyperbolicThin.raw_short_or_thick_axis, WP.Geometry.HyperbolicModel.ActualSurface.class_meets_thick_of_not_short")
对原真实PrimitiveAxis，证明period<2epsilon=1/2时其原primitiveLoop.Simple，且不同实际短primitive classes的原投影迹不交；每条真实primitive axis要么严格短于原阈值，要么存在点使所有非恒等deck位移≥原阈值。有限实际面积的原quotientSurface包装中，每个非短类遇到原Thick。

raw结论不需有限面积或ambient CompactSpace，等号阈值属于厚部支。原quotientSurface包装只保留其构造所需真实finitearea；不声称完整薄部拓扑分类。
:::


:::theorem "s2:r9:hyp-finite-area-packing" (lean := "WP.Geometry.HyperbolicModel.ActualSurface.primitiveGeometryOfFiniteArea, WP.Geometry.HyperbolicModel.ActualSurface.finiteArea_mem_short, WP.Geometry.HyperbolicModel.ActualSurface.packingClassicsOfFiniteArea, WP.Geometry.HyperbolicModel.ActualSurface.actual_thinCores_eq_shortCoreClasses, WP.Geometry.HyperbolicModel.ActualSurface.actual_thinCores_card_area_bound")
对同一实际离散自由SL商Γ及有限真实面积hf，证明全原primitive类的任意实length cutoff短谱有限，构造带精确membership的short Finset与完整原PrimitiveGeometry；在同一个quotientSurface Γ hf和primitiveGeometryOfFiniteArea Γ hf上构造原PackingClassics全部七字段，识别原thinCores与真正shortCoreClasses以及原coreCollar，保留实际长度、投影迹、面积与所有实cutoff含非正值。

PrimitiveGeometry/PackingClassics是同Γhf上的真实输出，不是额外输入。没有ambient compactness/预设Simple限制；仍不构造每个论文genus的有限余面积群、不实现genus-area、doubling或原moduli/WP共同对象。
:::


:::theorem "s2:r9:hyp-actual-area-count" (lean := "WP.Geometry.HyperbolicModel.ActualSurface.actual_short_card_bound, WP.Geometry.HyperbolicModel.ActualSurface.actual_short_card_bound_area, WP.Geometry.HyperbolicModel.ActualSurface.uniform_actual_primitive_count")
把已有条件性primitiveCount证明实例化到已构造的同Γhf原quotient/primitive/packing数据，证明全真实短谱card≤primitiveCountBound(A,L)（actual area≤A），以及取A为真实总面积的界；对任意实A,L先选C>0，再统一控制所有满足真实面积上界的离散自由有限面积商。

正常面积前提与C先于Γ的量词顺序保持；不把actual area替换为genus/cusp表达式，不声称Gauss–Bonnet、doubling、bordered surface或论文最终genus计数已接入。
:::


:::theorem "s2:r10:hyp-local-angle-area" (lean := "WP.Geometry.HyperbolicGaussBonnet.volume_semiIdealTriangle_derivative_angle_defect, WP.Geometry.HyperbolicGaussBonnet.semicircle_isometric_line, WP.Geometry.HyperbolicGaussBonnet.vertical_isometric_line, WP.Geometry.HyperbolicGaussBonnet.volume_closedSemiIdealTriangle, WP.Geometry.HyperbolicGaussBonnet.area_projected_semiIdealTriangle_angle_defect, WP.Geometry.HyperbolicGaussBonnet.area_projected_idealTriangle")
对实际上半平面中的semiIdealTriangle(c,R,a,b)，在R>0与0≤a≤b≤π范围证明真实双曲面积=b−a、含理想端点/退化边界；证明圆弧和垂直边来自真实等距直线，实际deriv的Poincaré角缺给出同一面积，闭边界不改变面积。对同一离散自由SL商，保留原投影在该实际单片上的InjOn条件，推出原OrbitSurface.area的相同角缺公式。

只给实际局部片；未构造任意曲面的有限三角剖分/finite-type或genus/cusp/Euler识别，不是全局Gauss–Bonnet、原BorderedGeometry或doubling实现。
:::


:::theorem "s2:r10:hyp-actual-parabolic-roots" (lean := "WP.Geometry.HyperbolicCusps.exists_actual_parabolic_cusp_frame, WP.Geometry.HyperbolicCusps.exists_actual_parabolic_root, WP.Geometry.HyperbolicCusps.horizontal_cyclic_free, WP.Geometry.HyperbolicCusps.horizontal_cyclic_discrete")
对原实际Γ≤SL(2,ℝ)，只在继承拓扑离散、实际ℍ作用自由、γ≠1与|trace γ|=2下，构造真实P、δ∈Γ、q≠0和m>0，使P⁻¹δP=±unipotent(q)、δ(Pz)=P(q+ᵥz)、|trace δ|=2、δ在整个Γ中primitive、γ=δ^m，且Commute η γ当且仅当η为δ的整数幂。另证明任意非零真实平移的正负SL代表生成真实离散自由循环群。

frame/primitive根/循环中心化子都是输出；不增加这些字段或有限面积前提。未证明horoball精确不变、cusp嵌入/面积、有限ends、finite-type或全局Gauss–Bonnet。
:::



:::theorem "s2:hyp:actual-cusps-compact-complement" (lean := "WP.Geometry.HyperbolicCusps.exists_actual_finite_area_cusp, WP.Geometry.HyperbolicCusps.finite_parabolicCuspClass, WP.Geometry.HyperbolicCusps.parabolicThinPart_eq_finiteCuspRegions, WP.Geometry.HyperbolicCompactCore.isCompact_parabolicTruncation, WP.Geometry.HyperbolicCompactCore.parabolicTruncation_eq_finite_complement, WP.Geometry.HyperbolicCusps.parabolicCuspClass_eq_iff") (uses := "s2:r10:hyp-actual-parabolic-roots, s2:r7:hyp-finite-area-thick, s2:r9:hyp-finite-area-packing")
对任意离散且在实际上半平面上作用自由的 SL₂（ℝ）子群 Γ，在同一个原 OrbitSurface 上构造真实开嵌入的非紧 cusp cylinder。对非恒等抛物元素及 0<e≤1/4，其 primitive 根和坐标是构造结果，原商面积准确等于 ofReal（2 sinh e），且为正、有限；此单个 cusp 结论不要求环境总面积有限。

在原实际商总面积有限的前提下，按原区域相等定义的尖点类，双向准确对应原 primitive 抛物元素的共轭或反向共轭；这些原类有限，整个原 parabolic thin part 恰由构造出的有限实际 cusp 区域族覆盖。原固定四分之一阈值的 parabolicTruncation 紧，且恰好是同一有限区域族之并的补集。实际商、面积、投影及阈值保持，没有把 cusp 清单或紧核作为假设。

这里只完成这一实际子义务。有限型、有限 CW、Euler 与 genus 识别、全局 Gauss–Bonnet、带边界几何及 DM/WP 共同实现仍待完成；不附加子群正规或环境紧致假设，也不宣称紧补集非空、连通或道路连通。
:::


:::theorem "s2:hyp:actual-cusp-boundaries" (lean := "WP.Geometry.HyperbolicCusps.actual_eighth_truncation_boundary, WP.Geometry.HyperbolicCusps.exists_cuspClassBoundary_circle, WP.Geometry.HyperbolicCusps.cuspClassBoundaries_pairwiseDisjoint, WP.Geometry.HyperbolicCusps.closed_annulus_eq_actualCuspBand, WP.Geometry.HyperbolicCusps.actualCuspBand_isClosedEmbedding, WP.Geometry.HyperbolicCusps.isCompact_actualCuspBand") (uses := "s2:hyp:actual-cusps-compact-complement")
在同一原实际商和原抛物尖点类上，有限原面积给出八分之一截断的紧性，且其完整环境拓扑frontier是有限两两不交真实圆周之并。单类圆周在0<e<1/4时无需环境总面积有限；对显式给定的primitive抛物元素及真实signed frame，在0<e<E<1/4时，原cusp区域的闭差恰为真实紧嵌入闭环带，保留原周期和真实圆柱映射。通用闭band像的紧性本身不需离散或自由。

不把环境frontier当作已构造的带边界流形，不宣称紧截断非空或连通；retraction、有限型、Euler、全局Gauss–Bonnet及DM/WP仍另有任务。辅助定理已给每个正深度的截断紧性，本节点只登记八分之一完整边界；不扩展严格内深度的边界嵌入至四分之一端点。
:::

:::theorem "s2:hyp:actual-core-retraction" (lean := "WP.Geometry.HyperbolicCusps.actualCoreRetraction, WP.Geometry.HyperbolicCusps.actualCoreRetraction_fixed, WP.Geometry.HyperbolicCusps.actualCoreStrongDeformation, WP.Geometry.HyperbolicCusps.actualCoreHomotopyEquiv, WP.Geometry.HyperbolicCusps.nonempty_actualCore, WP.Geometry.HyperbolicCusps.actualCore_compact_nonempty_pathConnected")
对任意原离散自由有限面积商，在同一实际八分之一紧截断上构造真实连续收缩和全程固定该核的强形变收缩，得到由原包含与收缩给出的同伦等价，并证明核非空且道路连通。原尖点类的真实signed frame在证明中构造，最终前提不预设核非空、连通或余紧。

此处不推出有限型、流形边界、Euler、全局GB或DM/WP。
:::


:::theorem "s2:hyp:actual-dirichlet-local" (lean := "WP.Geometry.HyperbolicDirichlet.boundedMovers_finite, WP.Geometry.HyperbolicDirichlet.dirichletCell_inter_closedBall_finset, WP.Geometry.HyperbolicDirichlet.exists_nearest_deck, WP.Geometry.HyperbolicDirichlet.iUnion_smul_dirichletCell, WP.Geometry.HyperbolicDirichlet.projection_dirichletCell_surjective, WP.Geometry.HyperbolicDirichlet.interiors_translates_disjoint")
对原离散群作用和任意实半径，真实Dirichlet域在闭球中恰由位移不超过2R的实际有限mover集合给出的原不等式切出。构造原轨道的真实最近点，证明原平移覆盖与原商投影满射；不同平移的内部不交仅保留自由作用前提。

不声称最近点唯一，不将局部有限切割当作全局有限边多边形、side pairing或有限型。
:::




:::theorem "s2:hyp:dirichlet-klein-geometry" (lean := "WP.Geometry.HyperbolicDirichlet.displacementGap_pos, WP.Geometry.HyperbolicDirichlet.explicit_ball_subset_interior, WP.Geometry.HyperbolicDirichlet.klein_image_dirichletCell, WP.Geometry.HyperbolicDirichlet.convex_klein_dirichletCell, WP.Geometry.HyperbolicDirichlet.exists_isometric_interval_dirichletCell, WP.Geometry.HyperbolicDirichlet.continuous_dirichletContraction")
同一Poincare胞腔有原量化内球，并在真实Klein坐标下是单位开盘内的半平面交。胞腔内任意两点由实际双曲等距实区间连接；所构造收缩连续。各结论使用原类型中各自的条件，不把仿射参数当双曲单位速度。
:::

:::theorem "s2:hyp:dirichlet-compact-area" (lean := "WP.Geometry.HyperbolicDirichlet.isCompact_actualCoreLift, WP.Geometry.HyperbolicDirichlet.volume_frontier_dirichletCell, WP.Geometry.HyperbolicDirichlet.isFundamentalDomain_dirichletCell, WP.Geometry.HyperbolicDirichlet.area_eq_map_restrict_dirichletCell, WP.Geometry.HyperbolicDirichlet.area_eq_volume_dirichletLift")
原胞腔的真实边界为Poincare零面积，故其覆盖与内部不交实现原面积基本域。原商面积正是同一胞腔限制测度的pushforward。总面积有限时，原八分之一核在此胞腔内的实际提升紧。
:::

:::theorem "s2:hyp:dirichlet-cusp-high-sites" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_high_window_gap, WP.Geometry.HyperbolicDirichlet.exists_primitive_high_window_gap, WP.Geometry.HyperbolicDirichlet.dirichletCell_frame_strip")
固定一个原八分之一核提升o。真实primitive抛物轨道在带符号frame中有精确有限高窗、由实际群元素取到的全轨道最大高度及正gap；原胞腔比较同时给出宽|q|的strip。frame需要时由真实primitive元素构造，不把最大值或gap作为额外输入。
:::

:::theorem "s2:hyp:dirichlet-high-tail-facets" (lean := "WP.Geometry.HyperbolicDirichlet.exists_dirichlet_high_tail_facets, WP.Geometry.HyperbolicDirichlet.exists_actual_center_all_primitive_high_tails")
在真实尖点截断高度之上，每个primitive尖点各自有一个已构造的有限原群比较集合，刻画整个高尾。有限面积条件下先选出同一个实际核内中心，再对所有primitive尖点给出这些数据；阈值和有限集合允许依尖点变化。
:::

:::theorem "s2:hyp:dirichlet-finite-cusp-lifts" (lean := "WP.Geometry.HyperbolicDirichlet.meetingPrimitiveLifts_finite, WP.Geometry.HyperbolicDirichlet.meetingClosedCuspLifts_finite, WP.Geometry.HyperbolicDirichlet.exists_compact_low_cusp_cover")
这里有限的是与胞腔相交的真实primitive矩阵提升以及真实闭尖点区域，不以有限共轭类代替提升集合。同一实际核和所有有限低带包含于一个构造出的紧集及实际闭球，胞腔剩余部分落在对应的高尾中。
:::

:::theorem "s2:hyp:dirichlet-global-finite" (lean := "WP.Geometry.HyperbolicDirichlet.exists_finite_dirichlet_comparisons, WP.Geometry.HyperbolicDirichlet.exists_actual_center_finite_dirichlet")
将紧低覆盖和各真实高尾接成一个有限原群集合F。对于给定实际核中心，它的距离比较精确刻画整个原上半平面的D(o)；另一端点同时构造该中心。没有把局部开邻域中的等式当作全域等式。
:::

:::theorem "s2:hyp:dirichlet-klein-compact" (lean := "WP.Geometry.HyperbolicDirichlet.fullKleinPolyhedron_subset_disk, WP.Geometry.HyperbolicDirichlet.exists_compact_full_klein_region, WP.Geometry.HyperbolicDirichlet.exists_actual_compact_full_klein_region")
在整个复平面定义有限半平面交，定义中没有单位盘截断。由真实有限Poincare面积证明它无闭单位盘外点，并对同一个F得到紧性及原Klein胞腔像的精确闭包。固定F的等式条件由前一实际生产定理供给，最终存在端点构造F和中心。
:::



:::theorem "s2:hyp:dirichlet-finite-vertices" (lean := "WP.Geometry.HyperbolicDirichlet.coe_dirichletVertices, WP.Geometry.HyperbolicDirichlet.convexHull_dirichletVertices, WP.Geometry.HyperbolicDirichlet.exists_actual_finite_dirichlet_vertices")
全平面的有限半平面区域有一个构造出的有限顶点集，恰含同一PF的全部真实极点。有限面积实际生产端点同时构造核心中心、原群比较集合和顶点集，证明它们的凸包正是PF和原Klein胞腔像的闭包；保留可能位于单位圆上的ideal vertices。
:::

:::theorem "s2:hyp:dirichlet-vertex-order" (lean := "WP.Geometry.HyperbolicDirichlet.orderedDirichletVertex_range, WP.Geometry.HyperbolicDirichlet.orderedDirichletVertex_arg_strictMono, WP.Geometry.HyperbolicDirichlet.exists_actual_argument_ordered_dirichlet_vertices")
围绕同一实际中心，按主辐角对全部真实顶点构造严格排序，range不遗漏任何顶点。有限面积实际生产端点同时证明至少三个顶点、非共线及排序单射，并用同一个PF核对完整range和凸包。相邻弦的支撑性、边界穷尽和side pairing仍留待后续。
:::



:::theorem "s2:hyp:dirichlet-supporting-faces" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_dirichlet_supporting_cover, WP.Geometry.HyperbolicDirichlet.exists_dirichlet_supporting_segment_cover") (uses := "s2:hyp:dirichlet-finite-vertices, s2:hyp:dirichlet-klein-compact")
对原Γ : Subgroup SL(2,ℝ)、\[DiscreteTopology Γ\]、\[IsCancelSMul Γ ℍ\]及原商有限总面积，actual producer构造原八分之一核中的o、同一F/hD及有限原contact段覆盖。给定o/F/hD的加强端点证明每项来自非零原comparison，整个contact恰为相应segment，全部PF在其非正侧，非退化openSegment无极点；不宣称有限cover每项都非退化。

仅同一原SL₂子群离散自由作用的实际有限面积Dirichlet/Klein几何；不关闭原S2-OBJ-HYP、HYP-CURVES、带边界曲面、finite type/有限CW、side pairing、Euler/genus、全局Gauss–Bonnet、DM/WP或MAIN。允许norm=1的真实ideal vertices；不套用删除ideal点的legacy polygon。
:::

:::theorem "s2:hyp:dirichlet-cyclic-boundary" (lean := "WP.Geometry.HyperbolicDirichlet.cyclic_edge_nonpos_on_full_polyhedron, WP.Geometry.HyperbolicDirichlet.frontier_eq_cyclic_neighbour_chords, WP.Geometry.HyperbolicDirichlet.cyclic_edge_eq_original_contact, WP.Geometry.HyperbolicDirichlet.cyclic_neighbour_ratio_im_pos, WP.Geometry.HyperbolicDirichlet.cyclic_neighbour_gap_pos_lt_pi") (uses := "s2:hyp:dirichlet-supporting-faces, s2:hyp:dirichlet-vertex-order")
保持同一Γ/o/F/hD/PF及原全部orderedDirichletVertex。每个finRotate相邻中心比严格正虚且主辐角在(0,π)；该edge affine在整个PF上非正。frontier\_eq\_cyclic\_neighbour\_chords给出完整双向等式，每条弦等于某个原γ:F的整个非零comparison contact；包括closing pair和单位圆ideal vertices，不删除任何理想点。

仅同一原SL₂子群离散自由作用的实际有限面积Dirichlet/Klein几何；不关闭原S2-OBJ-HYP、HYP-CURVES、带边界曲面、finite type/有限CW、side pairing、Euler/genus、全局Gauss–Bonnet、DM/WP或MAIN。允许norm=1的真实ideal vertices；不套用删除ideal点的legacy polygon。
:::

:::theorem "s2:hyp:actual-global-klein-polygon" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_global_klein_polygon") (uses := "s2:hyp:dirichlet-supporting-faces, s2:hyp:dirichlet-cyclic-boundary")
exists\_actual\_global\_klein\_polygon仅接收原Γ、\[DiscreteTopology Γ\]、\[IsCancelSMul Γ ℍ\]及实际有限面积；实际输出同一八分之一核o、F/hD、至少三个原完整极点和convex hull。原胞腔Klein像、closure、完整循环frontier、每边原comparison contact、closing非退化及所有real/ideal顶点norm≤1共同成立。这里的polygon是这些实际几何结论，不是尚未构造的带边界曲面/side pairing/finite CW。

仅同一原SL₂子群离散自由作用的实际有限面积Dirichlet/Klein几何；不关闭原S2-OBJ-HYP、HYP-CURVES、带边界曲面、finite type/有限CW、side pairing、Euler/genus、全局Gauss–Bonnet、DM/WP或MAIN。允许norm=1的真实ideal vertices；不套用删除ideal点的legacy polygon。
:::

:::theorem "s2:geometry30:sl-twoideal-angle-area" (lean := "WP.Geometry.HyperbolicGaussBonnet.slTwoIdealInteriorAngle_eq, WP.Geometry.HyperbolicGaussBonnet.volume_slClosedTwoIdealTriangle")
给定 S∈SL₂(ℝ)、p∈ℍ 及 Re(p)>0，以标准 (0,∞,p) 三角形的真实 SL 像为对象。其有限顶点 S·p 上的原 Poincare 缩放切向导数角保持标准角，完整闭三角形在原测度下的面积恰为 ofReal(π−该角)。
:::

:::theorem "s2:geometry30:actual-closed-facet-pairing" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_dirichlet_cyclic_side_partners")
对原离散自由且实际商面积有限的 Γ，构造 eighth-core 中心、原有限比较集及原 Dirichlet 区域等式。每个真实循环闭 facet 都有原非单位 Γ 标签，其逆变换把整个闭 facet 映到真实 partner，包含理想端点。
:::

:::theorem "s2:geometry30:actual-edge-involution" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_dirichlet_edge_involution")
同一实际 Dirichlet 多边形上，构造原接触确定的唯一非单位 Γ labels 和实际有限边排列。labels 单射，排列是无不动点的 involution，partner 标签为原逆元，且该逆 Γ 变换确实映射整个闭 facet；这些性质不是构造输入。
:::

:::theorem "s2:geometry30:actual-endpoint-reversal" (lean := "WP.Geometry.HyperbolicDirichlet.actualEdgePairing_endpoints_reverse, WP.Geometry.HyperbolicDirichlet.exists_actual_ordered_dirichlet_pairing")
原 inverse edge label 对同一闭 facet 的两个实际有序端点给出反向识别，原 finRotate 包含 closing edge，端点可在理想边界上。完整实际存在定理从相同 Γ 前提出发构造中心和有限比较集，不把端点识别或 pairing 当作输入。
:::

:::theorem "s2:geometry30:actual-vertex-word-holonomy" (lean := "WP.Geometry.HyperbolicDirichlet.actualVertexWord_action, WP.Geometry.HyperbolicDirichlet.actualVertexPeriod_pos, WP.Geometry.HyperbolicDirichlet.actualVertexHolonomy_eq_one_of_finite, WP.Geometry.HyperbolicDirichlet.exists_actual_dirichlet_vertex_cycle_words")
实际顶点排列取 next after partner。依真实 successive inverse Γ labels 左乘构造 words，对所有 k 证明原闭盘作用恰到该排列的第 k 次顶点；有限排列给出正最小周期。整个周期词固定原顶点，若该顶点范数小于1，则自由 ℍ 作用迫使原 Γ 中的词恰为1。另有同一实际中心和有限比较集上同时满足这些性质的完整存在构造。
:::

本 Geometry30 范围说明：twoideal 结果仅覆盖给定 SL 标准框架，未纳入 arbitrary-frame 构造，不能据此声称任意原理想端点已被规范化。实际 Γ、离散自由、有限原商面积，以及 given 结果的原 o/F/hD 和 finite 顶点条件均按完整正式类型保留。给定对象上的证明与实际存在构造分别登记；后者仅通过已验收紧核生产端点及其精确 PrimitiveAxis、QuotientSurface、Jordan 实现路径接入。ν 的周期尚未证明穷尽所有 quotient 顶点等价；未证明有限角和、ideal cusp 分类、CW/Euler、finite type 或全局 Gauss–Bonnet。

:::theorem "s2:area33:arbitrary-ideal-frame-area" (lean := "WP.Geometry.HyperbolicGaussBonnet.exists_ordered_ideal_frame_positive, WP.Geometry.HyperbolicGaussBonnet.exists_twoIdeal_normalizer_angle_area")
对真实单位圆理想端点及有限顶点，保留不同端点、原非共线和有向侧条件，内部构造正确次序的正侧 SL 框架与实际 normalizer。真实三角形在原 Poincare 测度下的面积由原导数角给出，不把框架存在性或面积公式作为输入。
:::

:::theorem "s2:area33:canonical-mixed-triangle-area" (lean := "WP.Geometry.HyperbolicGaussBonnet.canonicalKleinAngle_eq_derivatives, WP.Geometry.HyperbolicGaussBonnet.volume_canonicalClosedDiskTriangle_angle_defect")
每个有限顶点的 canonical 角都是该点自身 inverseKlein 弦曲线的原导数角，保留 Poincare 缩放；理想顶点角为0。对闭单位盘内原非共线端点，同一 canonical 三角形在全部有限／理想组合下的原面积，恰为 ofReal(π−三个实际顶点角)。
:::

:::theorem "s2:area33:actual-dirichlet-center-fan-area" (lean := "WP.Geometry.HyperbolicDirichlet.dirichletCell_eq_center_fan, WP.Geometry.HyperbolicDirichlet.area_univ_eq_sum_center_fan, WP.Geometry.HyperbolicDirichlet.sum_actual_dirichlet_center_angles")
对同一原 Γ、中心、有限比较集和区域等式，整个真实 Dirichlet 胞腔由循环中心三角形覆盖；交叠只落在已证原测度零的 radials，因此原商总面积等于这些实际三角形面积之和。原中心自身微分得到的中心角总和为2π，包含 closing edge 和理想邻顶点。
:::

:::theorem "s2:area33:actual-dirichlet-polygon-angle-area" (lean := "WP.Geometry.HyperbolicDirichlet.sum_actual_dirichlet_endpoint_angles, WP.Geometry.HyperbolicDirichlet.area_actual_dirichlet_polygon, WP.Geometry.HyperbolicDirichlet.exists_actual_dirichlet_polygon_area")
两族 fan 端点角在每个原顶点处合并为该顶点自身的实际角；有限顶点使用自己的 inverseKlein 微分，理想顶点角为0。由同一中心 fan 得到原实际商面积等于 ofReal((顶点数−2)π−顶点角和)。另有仅从原 Γ 正常前提出发，构造 eighth-core 中心及有限比较集并满足同一面积公式的实际存在端点。
:::

本 area33 范围说明：只覆盖原 Poincare 密度 y⁻²、同一个原 Dirichlet 胞腔与实际 mixed polygon 的面积—角公式。每个有限顶点使用自己的 inverseKlein 微分 L，原 closing edge 和 norm=1 顶点保留；不混入辅助归一化测度、legacy CanonicalTriangle 或共同中心 L。实际中心生产端点的 PrimitiveAxis、QuotientSurface、Jordan 角色仅按已验收父构造的精确路径接入，given 结果不借此伪作对象存在。单一数学根的33源 import 覆盖不等于每条 claim 都需要33源。未证明 ν／incident 顶点等价穷尽、完整 cycle 的有限角和、ideal cusp 分类、CW/Euler、genus 或全局 Gauss–Bonnet；不引入尚未识别的边界非退化或完整 Euler 接口，原延期根减少0。

:::theorem "s2:star28:local-star-corner-germs" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_dirichlet_local_star, WP.Geometry.HyperbolicDirichlet.exists_common_incident_corner_radius")
对原离散自由 Γ 和任意 o,z∈ℍ，内部构造正半径，球内相交的 tiles 恰为实际有限 incident 集，原 Poincare 测度按这些真实 pieces 分解。对同一有限面积多边形的真实有限顶点，全部 incident inverse corners 在同一个原 metric 球上同时具有精确 cone pullback germs。
:::

:::theorem "s2:star28:common-chart-angle-partition" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_common_chart_cone_tiling, WP.Geometry.HyperbolicDirichlet.sum_incident_actual_vertex_angles")
从原 Γ 正常前提构造同一实际中心和有限比较集；每个有限顶点的真实 incident cones 在共同 chart 中覆盖全部方向且内部不交。整个 cone partition 先经该同一 z 的共同 Lz 运输，再由实际 SL 导数识别各 inverse vertex 自身的原 Poincare 角，完整 incident 角和因此为2π。
:::

:::theorem "s2:star28:finite-nu-cycle-gamma-orbit" (lean := "WP.Geometry.HyperbolicDirichlet.actual_vertex_orbit_iff_iterate_before_period, WP.Geometry.HyperbolicDirichlet.sum_actual_finite_cycle_fiber_angles")
对同一实际有限顶点、任意 incident 起点及任意原顶点 index，证明完整原 Γ-orbit 的成员恰为原 ν 在最小正 period 前的全部 iterates。利用真实 incidence／orbit 识别，原有限 ν-class 的整个 fiber 在原 Poincare 顶点角下总和为2π，没有把 cycle 穷尽或角和当作输入。
:::

:::theorem "s2:star28:actual-polygon-count-area" (lean := "WP.Geometry.HyperbolicDirichlet.actual_polygon_count_defect_nonneg, WP.Geometry.HyperbolicDirichlet.area_actual_polygon_counts, WP.Geometry.HyperbolicDirichlet.toReal_area_actual_polygon_counts, WP.Geometry.HyperbolicDirichlet.exists_actual_polygon_count_area")
E 是原真实无不动点 side-pairing 的 edge quotient 数，Vfinite 是原 ν 限制在有限顶点上的实际 quotient 数。证明真实 defect 2π(E−Vfinite−1) 非负、原面积等于其 ofReal，并保留精确 toReal 等式；另外仅从原 Γ 正常前提构造满足同一计数面积式的实际中心和有限比较集。
:::

本 star28 范围说明：28源为七个完整已审包，PlanarConeLinkBoundary 仅保留一个原作者源。全部结论作用于同一原 Γ、多边形 D、真实 finite star 与 normalization；共同 chart 的 cones 必须同时运输到同一 z 的 Lz，随后识别各 inverse vertex 的原角。finite ν-cycle 确已识别完整原 Γ 顶点 orbit，count defect 的实非负性、ofReal 和 toReal 分别核对；E、Vfinite 仍只是原有限 quotients 的真实计数，不是已识别的 CW／Euler／genus。未证明理想 cusp 分类、一般 finite-type、Euler/genus 或全局 Gauss–Bonnet，原延期根减少0。数学根的28源 import 闭包不是每条 claim 都需要28源的声明。

:::theorem "s2:hyp-cusp32:actual-ideal-orbit-primitive" (lean := "WP.Geometry.HyperbolicDirichlet.actual_ideal_orbit_iff_cycle, WP.Geometry.HyperbolicDirichlet.exists_actual_primitive_ideal_cycle, WP.Geometry.HyperbolicDirichlet.exists_actual_ideal_cycle_parabolic_holonomy")
同一实际 Γ、原有序理想顶点、最小正 ν 周期：完整 Γ 轨道识别恰为该 cycle；同原 primitive cusp 的 holonomy 为 γ 或 γ⁻¹，实际有向 shift 正且绝对 trace 为2。
:::

:::theorem "s2:hyp-cusp32:actual-intrinsic-ideal-truncation" (lean := "WP.Geometry.HyperbolicDirichlet.actualHorocycleHeight_displacement, WP.Geometry.HyperbolicDirichlet.exists_exact_ideal_truncation_depth, WP.Geometry.HyperbolicDirichlet.exists_actual_exact_truncated_frontier")
原 depth δ 的真实 horocycle 高度 H=|q|/(2sinhδ)，不是 logarithmic 高度；从真实 primitive/frame 得任意指定正上界内同一个足够小 δ，原 Dδ 恰去掉原全部 ideal caps，frontier 精确为原 retained geodesic sides 与真实 horocycle cuts。
:::

:::theorem "s2:hyp-cusp32:actual-cycle-horoboundary-circle" (lean := "WP.Geometry.HyperbolicDirichlet.actualCycleArcProjection_eq_iff, WP.Geometry.HyperbolicDirichlet.actualCycleBoundaryHomeomorph_mk, WP.Geometry.HyperbolicDirichlet.exists_actual_ideal_cycle_boundary_circle")
每个原最小 ideal cycle 的原有限 horo arcs，在同一实际轨道商上其纤维恰原 cyclic endpoint relation（含最后到最初）；真实 quotient homeomorphism到同原 cuspRegion 的 frontier，并逐代表元与原投影交换。
:::

:::theorem "s2:hyp-cusp32:actual-retained-side-order" (lean := "WP.Geometry.HyperbolicDirichlet.actualRetainedSidePairing_parameter, WP.Geometry.HyperbolicDirichlet.actualRetainedSidePairing_order_reverse, WP.Geometry.HyperbolicDirichlet.actualRetainedSide_pair_extremal_endpoints")
原 inverse-label deck homeomorphism作用于同一 intrinsic δ 的 retained sides；参数是正分母 projective ρ=(1−t)A/((1−t)A+tB)，严格反序；非空 retained side 的真实 extrema在原partner反向对应且投影相同。
:::

:::theorem "s2:hyp-cusp32:actual-dirichlet-side-quotient" (lean := "WP.Geometry.HyperbolicDirichlet.actual_sideEqv_iff_projection, WP.Geometry.HyperbolicDirichlet.actualSideGluingHomeomorph_mk, WP.Geometry.HyperbolicDirichlet.exists_actual_side_gluing_homeomorph")
原 PF∩openDisk 实际侧关系的 EqvGen恰同原轨道投影纤维；其拓扑商真实 homeomorphic 到原 OrbitSurface，并在每个代表元上就是原 q∘K⁻¹。实际producer从原Γ/hf构造o/F/hD。
:::

:::theorem "s2:hyp-cusp32:actual-depth-core-side-quotient" (lean := "WP.Geometry.HyperbolicDirichlet.actual_restricted_sideEqv_iff_projection, WP.Geometry.HyperbolicDirichlet.actualDeepCoreSideGluingHomeomorph, WP.Geometry.HyperbolicDirichlet.exists_actual_deepCore_side_gluing_homeomorph")
原side链在同轨道投影纤维内逐步保留每个实际子集Y；同一 deepParabolicTruncation Γ δ 的真实受限侧商与原Core homeomorphic。任意δ的homeomorphism与δ>0的真实compact lift／actual oFhD producer严格分开。
:::

本 cusp32 仅接入同原Γ理想cycle／primitive、真实intrinsic cap与精确截断、cycle horoboundary圆周商、retained配对反序及同原OrbitSurface／Core的实际侧商。三根5/19/16的union库存32，不是每claim必要proofscope；PI只是运营先序。retained singlearcs、Jordan、CW、Euler、genus和原HYP/finiteType/globalGB均未关闭。



:::theorem "s2:hyp:core-relative-cw" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_core_relative_two_cell")
原群及同一中心、有限比较数据在任意给定深度界内产生同一个实际截断核和一张真实相对二维胞腔。基底是完整提升前沿的商像，包含测地接缝；特征映射来自实际Jordan闭填充，内部双射到该基底的补集。
:::

:::theorem "s2:hyp:core-finite-cw-type" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actualCoreAbsoluteCW_at_configuration, WP.Geometry.HyperbolicDirichlet.exists_actual_surface_finite_CW_type")
同一组尖点生成元、坐标框架和深度同时给出原生零、一维胞腔及一张真实二维胞腔。完整绝对CW的低维映射逐点保留原retained与horocycle弧，胞腔数为有限角类加理想点数、无向边类加理想点数和一张二维胞腔；同深度核与原商曲面同伦等价。这不识别Euler数、genus或高次同调。
:::

:::theorem "s2:hyp:cusp-frontier-cw" (lean := "WP.Geometry.HyperbolicDirichlet.actualCuspFrontierCW_card, WP.Geometry.HyperbolicDirichlet.actualCuspFrontierCW_native, WP.Geometry.HyperbolicDirichlet.exists_actual_cusp_frontier_CW")
在真实尖点frontier上构造有限circle CW，胞腔参数逐点是原生horocycle分段。顶点数和边数均为原周期，单边loop允许闭参数区间两端映到同一点；这不是包含测地接缝的完整核一维骨架。
:::

:::theorem "s2:hyp:joint-cusp-collars" (lean := "WP.Geometry.HyperbolicDirichlet.actualIdealParabolicClass_surjective, WP.Geometry.HyperbolicCusps.actualCoreBoundaryComponents_card, WP.Geometry.HyperbolicCusps.actualCoreInwardCuspCollar_zero, WP.Geometry.HyperbolicCusps.actualCoreInwardCuspCollars_disjoint, WP.Geometry.HyperbolicDirichlet.exists_actual_joint_cusp_collars")
原理想顶点的真实循环类穷尽同群全部尖点类，并识别核frontier的连通分支。普通数学前提产生同深度的所有互不相交外部尖点圆柱及向核内的open collars，零层逐点是原horocycle。保持signed周期和明确的绝对周期homeomorphism，不声称完整曲面atlas或Euler、genus结论。
:::


本 HYPcore32 范围说明：B1 是完整提升前沿的商像，包含测地 seams；Core 的 frontier 仅为 cusp boundary。每个原 producer 内部保持其实际 γ/P/q/δ，四个结果的独立存在见证不自动是同一个见证。若需 CW 和 collars 同深度，须在原 surface-CW 的实际见证上实例化已有配置化构造，本登记不增加这样的联合定理。绝对有限 CW 或有限 CW 同伦型不提供 Euler、genus、高次同调、global GB、曲面有限型 homeomorphism 或完整 atlas，原 HYP 项目与原对象义务保持开放。


:::theorem "s2:hyp-analytic10:boundary-atlas" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_core_boundary_atlas, WP.Geometry.HyperbolicDirichlet.actualCoreAtlasBoundaryComponentsEquiv")
同一原Γ和实际Core上，构造真实半平面atlas与order0流形；normal坐标零层恰原ambient frontier，模型边界的连通分支实际等价原全部parabolic cusp classes，保留空尖点情形。
:::

:::theorem "s2:hyp-analytic10:finite-positive-atlas" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_core_finite_positive_native_atlas")
保留同一原Core拓扑和named reoriented atlas，实际构造有限图册；真实overlap有两侧real-analytic正det延拓germ，不直接对raw clamp求导，也不把它当全局orientation类。
:::

:::theorem "s2:hyp-analytic10:analytic-inclusion" (lean := "WP.Geometry.HyperbolicDirichlet.exists_actual_core_finite_analytic_native_atlas_inclusion, WP.Geometry.HyperbolicDirichlet.actualFiniteReorientedCoreIsManifoldOne")
同一finite reoriented atlas由实际germ glue得到IsManifold ω，原Subtype.val到OrbitSurface real-analytic；对同一原配置的既有lemma明确降到C1。各producer内使用同一γ、P、q、δ，跨目标不推断独立存在的δ相等。
:::

本HYPanalytic10仅三whole包10源；保留原Γ离散自由、有限面积、o/F/hD、ho、signed q非零和正depthBound等逐条完整正常前提。同一实际Core、原拓扑、原charted-space及真实boundary-cusp数据，不另造抽象Carrier或desired regularity字段。global orientation、Euler、higher homology、genus、Gauss-Bonnet及原HYP/WP/MAIN仍开放；DM24和CCH22仅运营门，不是数学父。



:::theorem "s2:rational25:core-homology" (lean := "WP.Geometry.HyperbolicCusps.actualCoreRationalHomologyIso, WP.Geometry.HyperbolicCusps.actualCoreRationalHomologyIso_hom, WP.Geometry.HyperbolicCusps.actualCoreRationalHomologyIso_inv, WP.Geometry.HyperbolicCusps.actualCoreRationalH0Iso, WP.Geometry.HyperbolicCusps.finrank_actualCoreRationalH0")
同一原离散自由Γ、实际有限面积、同一0<δ<1/4；给原OrbitSurface与deepParabolicTruncation的全n同调同构及真实retraction/inclusion maps，并给原Core的H零同构ℚ与有限秩1。无一般Core高阶有限性、Euler或genus结论。
:::

:::theorem "s2:rational25:relative-acyclic" (lean := "WP.Topology.RelativeSingular.δ_naturality, WP.Topology.RelativeSingular.exact_at_relative, WP.Geometry.HyperbolicCusps.actualCoreTopPair_inclusionMap, WP.Geometry.HyperbolicCusps.isIso_actualCoreTopPair_inclusionMap, WP.Geometry.HyperbolicCusps.isZero_actualCore_relative_homology")
对原嵌入TopPair构造真实相对复形与自然连接同态；同一原Γ/面积/δ给Core inclusion诱导全次数同构，实际Core pair相对有理同调为零，不假设cellular或excision接口。
:::

:::theorem "s2:rational25:interval" (lean := "WP.Topology.RationalHomology.zeroFiniteIso, WP.Topology.RationalHomology.unitDisk_finite, WP.Topology.RationalInterval.relativeH1Iso, WP.Topology.RationalInterval.relative_finite, WP.Topology.RationalInterval.mapped_generator_boundary")
保原未正规化有理singular chain；离散有限点集H零/可缩空间同调与实际区间端点pair计算，Finite证明先于finrank，连接同态为真实端点差。
:::

:::theorem "s2:rational25:small-chains" (lean := "WP.Topology.RationalSingularChains.coordinates, WP.Topology.RationalSingularChains.cover_shortExact, WP.Topology.RationalSingularChains.smallRelativeIso, WP.Topology.RationalSingularChains.smallRelative_factorization")
在真实开覆盖上构造按实际simplex支撑定义的小链、坐标分裂、短正合与原relative quotient的相容同构，保全部次数与普通覆盖前提。
:::

:::theorem "s2:rational25:subdivision" (lean := "WP.Topology.RationalSubdivision.singularSubdivisionHomotopy, WP.Topology.RationalSubdivision.smallSubdivisionHomotopy, WP.Topology.RationalSubdivision.singularSubdivision_preserves_small, WP.Topology.RationalSubdivision.singularPrism_preserves_small")
实际Sd/P与singularSubdivisionHomotopy、小链限制同伦；逐simplex真实支撑保持，不输入抽象excision或CW附着规格。
:::

:::theorem "s2:rational25:excision" (lean := "WP.Topology.RationalSubdivision.chain_eventually_small, WP.Topology.RationalSubdivision.smallInclusion_quasiIso, WP.Topology.RationalSubdivision.excision_quasiIso, WP.Topology.RationalSubdivision.excision_homology_isIso")
细分次数可依赖该有限链，不偷换全链统一阈值；实际小链inclusion与原relative excision map是QuasiIso并给全n诱导isIso。
:::

:::theorem "s2:rational25:circle-disk" (lean := "WP.Topology.RationalCircle.circleH1Iso, WP.Topology.RationalCircle.circle_finite, WP.Topology.RationalCircle.circle_finrank, WP.Topology.RationalCircle.delta_generator_points, WP.Topology.RationalDiskBoundary.boundaryCircleHomeomorph, WP.Topology.RationalDiskBoundary.relativeH2Iso, WP.Topology.RationalDiskBoundary.relative_finite, WP.Topology.RationalDiskBoundary.relative_finrank, WP.Topology.RationalDiskBoundary.delta_generator")
原trueCircle、实际maxnorm嵌套D二/B与真实pair；全n同构、Finite先于rank、真实带符号连接生成元。非一般CW attachment、Euler、genus或Gauss–Bonnet。
:::

本RationalTopology25保七个whole包、25源的原有理singular链和实际Core/相对pair/区间/小链/细分/excision/圆与嵌套方盘对象。全部213完整正常类型、43实际数据值及36逐claim角色按当前生产结果验证；Core保原离散自由Γ、实际有限面积与同一正δ小于四分之一。逐有限链细分阈值依赖该链，Finite先于rank；没有一般CW附着、Euler、genus或Gauss–Bonnet结论。数学父边界只用实际AtDepth及真实圆/方盘所需两generic源，不把HYP32全部接口当输入；HYPanalytic10、CCH22和DM24仅运营次序。



:::theorem "s2:hyp-common-orientation6:cw-analytic-common" (lean := "WP.Geometry.HyperbolicDirichlet.actualCore_frontier_subset_CWBoundaryImage, WP.Geometry.HyperbolicDirichlet.actualCoreFixedConfiguration_analyticCompatibility, WP.Geometry.HyperbolicDirichlet.exists_actual_surface_finite_analytic_CW_common_realization")
同一原Γ与CW选出的γ、P、q和正δ上保留真实characteristic map、cells、边界与cusp collars，并在原拓扑安装同一有限解析atlas。真实manifold boundary仅包含于CW graph；不声称二者相等。
:::

:::theorem "s2:hyp-common-orientation6:continuous-cotop-orientation" (lean := "WP.Geometry.HyperbolicDirichlet.actualCore_tangentBundleCore_coordChange_det_pos, WP.Geometry.HyperbolicDirichlet.actualCorePositiveCotopForm_spec, WP.Geometry.HyperbolicDirichlet.actualCoreOrientationRay_eq_native, WP.Geometry.HyperbolicDirichlet.actualCoreOrientationRay_eq_blend, WP.Geometry.HyperbolicDirichlet.exists_actual_core_continuous_orientation")
在同一实际Core切丛上构造连续处处非零cotop form；其方向ray与每个native chart及有限从属partition一致。联合工具只对CW原选配置调用已证固定配置routine，不拼接独立存在的两个深度。
:::

本common orientation仅两个whole包六源，联合工具先选同一实际CW配置，再在原切丛上调用固定配置的连续非零cotop form及native chart、partition独立方向ray。同一原离散自由有限面积Γ、o/F/hD、ho和正depthBound全部正常前提保留，signed q与空尖点允许。真实manifold boundary仅包含于CW graph；无第七formal辅助源，不声称Euler、genus或global Gauss–Bonnet。DMSheaf7仅运营次序。


:::theorem "s2:euler12:top-finite-native-graph-homology" (lean := "WP.Topology.RationalNativeGraph.finite, WP.Topology.RationalNativeGraph.higher_isZero, WP.Topology.RationalNativeGraph.euler_identity")
原实际 quotient graph，允许空图、loops、平行边和孤立顶点；全阶有限性、二阶起为零、真实 Betti 差等于顶点减边。
:::


:::theorem "s2:euler12:hyp-actual-core-one-skeleton-homology" (lean := "WP.Topology.RationalActualCoreGraph.finite, WP.Topology.RationalActualCoreGraph.higher_isZero, WP.Topology.RationalActualCoreGraph.euler_identity")
原 B₁ 包括边界和 geodesic seams；同一 Γ、有限 Dirichlet 数据、实际截断条件及全 orbit Vf 识别。全阶有限且 Betti 差为 Vf−E，不把整个 B₁ 当作 cusp collars。
:::


:::theorem "s2:euler12:hyp-actual-core-singular-euler-area" (lean := "WP.Topology.RationalActualCoreEuler.orbit_finite, WP.Topology.RationalActualCoreEuler.orbit_higher_isZero, WP.Topology.RationalActualCoreEuler.area_euler, WP.Topology.RationalActualCoreEuler.toReal_area_euler")
任意离散自由 Γ 的有限 full area；真有理 Betti 和定义 χ，保留 H₂；同 δ 实际 retraction/inclusion 接原 OrbitSurface，原实际面积为 −2πχ，ENNReal 与实数陈述均有非负依据。
:::


:::theorem "s2:euler12:top-finite-hausdorff-cw-singular-euler" (lean := "WP.Topology.RationalClassicalCW.finite_two_dimensional_singular_euler")
X : Type0，原 Hausdorff CW、FiniteType 和所有 n≥3 的 cell 为空；全阶同调先有限后 rank，β₀−β₁+β₂ 等于原三类胞腔交替个数。真实 B⊔D attachment 与保旧 H₂ 的 MV 支持原有限二胞腔归纳。
:::


:::theorem "s2:euler12:hyp-same-given-b-cellular-euler" (lean := "WP.Topology.RationalActualCellularEuler.surfaceCellularEulerClassics")
给定 B : BorderedGeometry.\{0,v\}、同一 full 实际 quotient 的 surface 等式及 B 原有 Gauss–Bonnet 数据；构造这个 B 的 SurfaceCellularEulerClassics，字段量化其任意 genuine Hausdorff CWModel。B 和 primitive family 仍给定，CWModel 不是本包新产物。
:::


本批仅限上述图、实际 Core 奇异 Euler、有限 Hausdorff CW 定理及给定同 surface 的 B 的接口构造；没有构造实际 BorderedGeometry，不宣称 genus、一般测地边界 Gauss–Bonnet 或主定理共同实现。



:::theorem "s2:hyp:convex8:complete-boundary" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.complete_geodesic_boundary, WP.Geometry.HyperbolicModel.ConvexDomain.frontier_volume_zero")
同一原 C 的局部真实测地边界推出每个边界点位于完整边界测地线上，且原 Poincare 面积为零。只保留各完整类型的普通几何输入，不假设想要的 complete boundary。
:::

:::theorem "s2:hyp:convex8:actual-quotient" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.restrictedProjection_openQuotient, WP.Geometry.HyperbolicModel.ConvexDomain.exists_local_projection_isometry, WP.Geometry.HyperbolicModel.ConvexDomain.canonicalArea_apply, WP.Geometry.HyperbolicModel.ConvexDomain.boundary_area_zero, WP.Geometry.HyperbolicModel.ConvexDomain.local_area, WP.Geometry.HyperbolicModel.ConvexDomain.quotientSurface, WP.Geometry.HyperbolicModel.ConvexDomain.quotientSurface_projection_value, WP.Geometry.HyperbolicModel.ConvexDomain.quotientSurface_boundary_null")
在原任意 Γ 及同一 C 上构造原 orbit image Q 的子空间度量、原投影和 canonical area，并在离散自由作用、闭凸不变域、非空 interior、局部测地边界及 area(Q) 有限的正常前提下构造原 QuotientSurface。各基础结论保其更小完整类型；没有 whole ambient area 有限或 compact 输入。
:::

:::theorem "s2:hyp:convex8:univ-compatibility" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.wholeIdentification_project, WP.Geometry.HyperbolicModel.ConvexDomain.wholeIdentification_area")
仅这两条全域特化保留原 area(univ) 有限前提；同一实际 univ quotient 与原 ActualSurface quotient 的投影和面积经真实识别相容，不将 whole-area 前提提升到一般域。
:::

:::theorem "s2:hyp:convex8:ambient-axes" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.hyperbolicAxis_mem, WP.Geometry.HyperbolicModel.ConvexDomain.primitiveAxis_range_subset, WP.Geometry.HyperbolicModel.ConvexDomain.restrictAxis, WP.Geometry.HyperbolicModel.ConvexDomain.class_representative, WP.Geometry.HyperbolicModel.ConvexDomain.period_class, WP.Geometry.HyperbolicModel.ConvexDomain.trace_class, WP.Geometry.HyperbolicModel.ConvexDomain.ambient_trace_subset")
在同一不变闭测地凸域 C 中，从真实正负 orbit 极限导出全部原 ambient primitive axes 留域；restrict/forget 保原 deck、axis、period，原完整无向类关系及 projected trace 真实相容。给定 raw 轴或原类是正常几何对象，不是 wanted axes/spectrum/interface producer 前提。不要求 compact 或 whole-area finite。
:::

:::theorem "s2:hyp:convex8:compact-spectrum" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.area_finite_of_compact_image, WP.Geometry.HyperbolicModel.ConvexDomain.mem_compactShortClasses, WP.Geometry.HyperbolicModel.ConvexDomain.compactQuotientSurface")
compact actual Q 通过原局部有限 measure 给 finite area(Q)，原 localShortClasses(Q) 用已证全 trace 留 Q 消去 meetsQ，得到每个 real L 的完整短谱。仍同一原 quotientSurface、Γ/C/Q 与 canonical area，不用 ambient compact 或 whole-area finite。
:::

:::theorem "s2:hyp:convex8:common-primitive" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.primitiveGeometryOfCompactDomain, WP.Geometry.HyperbolicModel.ConvexDomain.compactPrimitiveGeometry_trace, WP.Geometry.HyperbolicModel.ConvexDomain.compactPrimitiveGeometry_short_empty")
原全部九字段 PrimitiveGeometry 确在上述同一个 quotientSurface hfiniteQ 上，原 classes/axis/length/trace/short 保持共同识别。紧 Q 下 finite area 为已证导出；Subsingleton Γ 的空类/空短谱分支保留，无 Nontrivial 或 primitive-witness 假设。包含 boundary classes，不声称 simple/interior 或 B/有限型/Euler/GB。
:::

本八源共同实现同一实际凸域商、canonical area 与原全部九字段 PrimitiveGeometry；边界目录、B/有限型、Euler/genus/GB/MAIN 仍开放。



:::theorem "s2:hyp:boundary4:components" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.normalized_complete_boundary, WP.Geometry.HyperbolicModel.ConvexDomain.finite_boundary_components, WP.Geometry.HyperbolicModel.ConvexDomain.boundaryLineTrace_eq_component")
边界是同一 Q=πΓ(C) 内的真实 ambient frontier；从原局部测地边界证明完整 normalized line、其真实投影恰为开闭连通分支，并在紧 Q 下证明有限分支。每条保其原更小完整类型；不假投影 globally closed/proper 或 wanted full-line/finite-components。
:::

:::theorem "s2:hyp:boundary4:stabilizers" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.boundary_axis_fiber, WP.Geometry.HyperbolicModel.ConvexDomain.boundary_axis_positive_shift, WP.Geometry.HyperbolicModel.ConvexDomain.boundary_axis_generator, WP.Geometry.HyperbolicModel.ConvexDomain.exists_boundary_circle_homeomorph")
在原真实 normalized boundary line 上，原 deck fiber 恰为实际 shifts；紧投影分支亲证正 shift、least positive primitive generator 和整个稳定子恰为其整数幂。实际 AddCircle homeomorphism 逐参数等原 πΓ(axis t)，不把正 shift 或 wanted stabilizer 当输入。
:::

:::theorem "s2:hyp:boundary4:original-classes" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.boundary_axes_same_class, WP.Geometry.HyperbolicModel.ConvexDomain.boundaryComponentsEquivPrimitive")
同一实际边界上的原 raw axes 投影相交则给出原 Γ 共轭/取逆无向类相同；真实 ConnectedComponents 与原 boundary-trace primitive subtype 构造 Equiv。给定 raw axes 是正常对象，Equiv 来自真实 axis/stabilizer 构造，不是任意 cardinality 配对。
:::

:::theorem "s2:hyp:boundary4:length-catalog" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.mem_compactBoundaryCatalog, WP.Geometry.HyperbolicModel.ConvexDomain.card_compactBoundaryCatalog, WP.Geometry.HyperbolicModel.ConvexDomain.boundary_class_circle")
原完整 primitive classes 上的 Finset membership 恰为原 trace 包含真实 frontier，card 恰为真实分支数；每目录 class 的 AddCircle period 恰为原 Classes.length，嵌入值恰为原 q(axis) image。没有 spectral cutoff、desired period 或 simple/interior 假设。
:::

:::theorem "s2:hyp:boundary4:same-pg-empty" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.compactPrimitiveGeometry_boundary_catalog, WP.Geometry.HyperbolicModel.ConvexDomain.compactBoundaryCatalog_empty_of_boundary_empty, WP.Geometry.HyperbolicModel.ConvexDomain.compactBoundaryCatalog_empty_of_trivial")
目录与同 Γ/C/Q/canonical area 上原实际 PrimitiveGeometry.trace 的边界包含严格 iff；保其原闭凸域和非空 interior 的正常条件，仅该 PG 端点使用这些额外条件。empty boundary 及 Subsingleton Γ 给空目录，允许空 boundary；未构造 B/finiteCW/Euler/genus/GB/MAIN。
:::

本四源仅真实紧凸域商的完整测地边界有限目录、原 primitive 稳定子、精确原 length 圆周及同一 PG trace 相容；不构造 B/finiteCW/Euler/genus/GB/MAIN。



:::theorem "s2:hyp:finitecw10:finite-support" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.exists_fundamentalDomain_finite_cut, WP.Geometry.HyperbolicModel.ConvexDomain.exists_fundamental_finite_frontier_support")
同原给定 o 的 K=DΓ(o)∩C 以及真实有限 mover/测地边界支撑；不假 polygon 或有限纤维。
:::

:::theorem "s2:hyp:finitecw10:relative-disk" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.exists_fundamental_disk_homeomorph, WP.Geometry.HyperbolicModel.ConvexDomain.exists_compact_convex_relative_two_cell_at_center, WP.Geometry.HyperbolicModel.ConvexDomain.exists_actual_compact_convex_relative_two_cell")
同原 qK 和 max norm 闭球上的 χ；真实 interior/sphere 与 frontier 识别，B₁含 seams。
:::

:::theorem "s2:hyp:finitecw10:one-skeleton" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.exists_fundamental_true_faces, WP.Geometry.HyperbolicModel.ConvexDomain.exists_actual_compact_convex_boundary_CW_at_center, WP.Geometry.HyperbolicModel.ConvexDomain.actualCompactConvexBoundaryCW_native")
真实 extreme vertices、投影面去重及完整 open fibers 供应经典有限一CW，native map 为同一 qK/arc。
:::

:::theorem "s2:hyp:finitecw10:absolute-cw" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.exists_actual_compact_convex_absolute_CW_at_center")
一次 f 配置和同给定 o 的 χ；lowEquiv 运输原0/1胞腔，唯一2map恰为此χ。
:::

:::theorem "s2:hyp:finitecw10:betti-euler" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.exists_actual_compact_convex_singular_euler_at_center")
同一实际 CW 给所有 rational Hn有限和 H(n+3)=0；保留H2，β0−β1+β2=Vq−Eq+1。
:::

:::theorem "s2:hyp:finitecw10:given-b" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.exists_finiteSurfaceCWModel_of_surface_eq")
只在已给 B 和 hB 下构造原七字段 F，Carrier与refl结论准确；不构造 B/PG/Axis，不把独立Euler witness强行认同。
:::

本十源只证明同原给定中心的实际有限CW与奇异Betti Euler；第六项给定B/hB才构造F，独立于Euler存在性witness。B、canonical area/角/边共同识别、area–Euler、genus、GB、BoundaryRealization及MAIN仍OPEN。



:::theorem "s2:hyp:areaeuler8:actual-area" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.canonicalArea_eq_volume_fundamentalDomain, WP.Geometry.HyperbolicModel.ConvexDomain.canonicalArea_pos")
同原 Γ/C/o、实际 K 与 restricted canonicalArea；不使用整群有限面积。
:::

:::theorem "s2:hyp:areaeuler8:ordered-cycle" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.orderedAffineVertex_strictConvexCycle, WP.Geometry.HyperbolicModel.ConvexDomain.cyclicTrueFaceEquiv")
原有限极点与 true faces 的严格凸循环，保原 inverse Klein 坐标。
:::

:::theorem "s2:hyp:areaeuler8:polygon-defect" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.volume_preimage_convexHull_eq_sum_closedPolygonFan, WP.Geometry.HyperbolicModel.ConvexDomain.exists_actual_compact_convex_polygon_area_at_center")
同原真实 polygon，径向零测重叠与实际各顶点角给原面积缺损。
:::

:::theorem "s2:hyp:areaeuler8:vertex-angles" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.sum_restricted_incident_angles_of_interior, WP.Geometry.HyperbolicModel.ConvexDomain.sum_restricted_incident_angles_of_boundary")
同 C 内真实 full/half tile star；内点 2π、物理边界 π。
:::

:::theorem "s2:hyp:areaeuler8:boundary-counts" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.true_faces_card_eq_physical_add_twice_seam, WP.Geometry.HyperbolicModel.ConvexDomain.physical_projected_edges_eq_vertices")
真实 physical1/seam2 纤维与 native darts 双计数，保留 loop 两端。
:::

:::theorem "s2:hyp:areaeuler8:area-betti-euler" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.canonicalArea_eq_neg_two_pi_bettiEuler, WP.Geometry.HyperbolicModel.ConvexDomain.compact_convex_bettiEuler_negative")
同一次 e/f/χ/qK 的真实 Betti Euler：面积等于负 2π Euler 且 Euler 为负，保留 H2。
:::

本八源同原Γ/C/o与一次实际e/f/χ/qK，restricted canonical area等于负2π乘真实奇异Betti Euler且Euler为负；保留H2。B、genus、Gauss–Bonnet总理论与MAIN仍OPEN。



:::theorem "s2:hyp:topology-h2-7:connected-no-parabolic" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.pathConnectedSpace_compactConvexQuotient, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvexRationalH0Iso, WP.Geometry.HyperbolicModel.ConvexDomain.nonidentity_abs_trace_gt_two, WP.Geometry.HyperbolicModel.ConvexDomain.isEmpty_parabolicCuspClass")
原离散自由 Γ、同一不变测地凸 C 和实际紧商 Q，给 Q 路径连通及原有理H0同构；真实统一位移下界和域内抛物轨道中点排除非单位抛物元。各完整定理保其自身闭性、内点及紧性正常条件，不加正规、无挠或所求结论。
:::

:::theorem "s2:hyp:topology-h2-7:native-surface" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.actual_compact_convex_surface_topology, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_model_boundary_iff, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_boundary_circle_same_geometry")
同一紧凸域商 Q 的真实原生正半平面图、零阶流形与方向芽；图模型边界等于物理边界，原 BoundaryPrimitiveClass 的实际 AddCircle 长度参数同一投影轴迹。保原正常边界类对象，传递 PrimitiveAxis 引用不是未实现接口参数；不宣称边界 CW、genus 或 GB。
:::

:::theorem "s2:hyp:topology-h2-7:single-disk-kernel" (lean := "WP.Topology.RationalSingleDisk.secondAttachingKernelEquiv, WP.Topology.RationalSingleDisk.secondScalarKernelEquiv, WP.Topology.RationalSingleDisk.second_finrank_le_one, WP.Topology.RationalMayerVietoris.coverSequenceMap, WP.Topology.RationalMayerVietoris.connecting_naturality")
一般有限原生图与一个实际盘附着的有理H2等于原附着映射的核，并等于经球面H1坐标的标量边界算子之核，故维数至多1；原开覆盖映射给 MV 连接同态自然性。保正常 T2、连续覆盖映射和有限图条件，不把核强置零或填想要的符号系数。
:::

:::theorem "s2:hyp:topology-h2-7:actual-h2-kernel" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.actualSecondKernelEquiv, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_second_finrank_le_one")
同一个实际 Γ、C、o、Q 和选择的基本盘提升原绝对 CW 特征映射与相同边界附着，从而实际H2核同构及维数至多1。无任意另选模型同调替代，不声称物理有符号系数、H2为零、边界genus或Euler新结论。
:::

:::theorem "s2:hyp:topology-h2-7:upstairs-frontier" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.upstairsFrontierGraph, WP.Geometry.HyperbolicModel.ConvexDomain.attachingBoundary_frontierProjection, WP.Geometry.HyperbolicModel.ConvexDomain.attaching_homology_frontierProjection")
给定同一原基本凸盘及其正常仿射区域识别，构造楼上真实 frontier 图；同一个球面边界经 homeomorph 后的附着映射等于实际 frontier 投影，且H1图交换。没有把物理符号求值或H2零结论当输入或输出。
:::

本七源仅实际紧凸商的连通无抛物、原生边界图和物理单盘H2核与楼上frontier图相容；未证明物理有符号系数、H2为零、genus、B/GB或MAIN。



:::theorem "s2:hyp:h2-dichotomy7:signed-attaching" (lean := "WP.Topology.RationalNativeGraph.normalizedMap_deltaCoordinates, WP.Geometry.HyperbolicModel.ConvexDomain.exists_projectedFaceParameter, WP.Geometry.HyperbolicModel.ConvexDomain.actualFrontierCycle_spans, WP.Topology.RationalNativeGraph.cyclePushforward_single_edge")
原有限原生图上的真实有符号端点坐标与同一 Γ、C、o 的实际面参数重参数相容，实际楼上 frontier 的循环生成元及单边推送公式作用于同一附着投影；保留全部正常有限性、离散自由作用、凸性与基本盘识别条件，不把系数符号或零结论当接口字段。
:::

:::theorem "s2:hyp:h2-dichotomy7:physical-h2-zero" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.frontierProjection_cycle_nonzero, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_physical_H2_isZero, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_physical_H2_finrank")
同一实际紧凸域商 Q 的物理边界非空时，实际 frontier 投影循环非零使原附着 H1 映射单射，真实 rational H2 是零对象并且先有有限性再给 finrank 为0。保原任意离散自由 Γ、闭不变测地凸 C、有内点和局部测地边界的各完整条件，不加正规或想要的 H2 零假设。
:::

:::theorem "s2:hyp:h2-dichotomy7:closed-h2-dichotomy" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.closed_cyclic_face_fiber_card_two, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_closed_H2_equiv, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_closed_H2_finrank, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_H2_finrank_dichotomy, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_bettiEuler_H1_dichotomy")
同一真实 Q 的物理边界为空时，原面识别的双纤维反序配对使附着循环相消，原 rational H2 与 ℚ 线性同构且 finrank 为1；合并非空物理边界分支得到同 Q 的 H2 和真 Betti Euler 与 H1 分岔。保留普通紧凸域、实际基本盘和原归一化，不把 χ 定义为所求 cellcounts，不宣称 B、genus、GB 或 MAIN。
:::

本七源只同一实际紧凸域商的有符号附着、物理边界非空 H2零和闭边界 H2≃ℚ及真实Betti分岔；原 B/genus/GB/MAIN尚未完成。

:::theorem "s2:hyp:paired-disk9:affine" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.affineSideParameterHomeomorph, WP.Geometry.HyperbolicModel.ConvexDomain.affineSideParameter_projection_arc, WP.Geometry.HyperbolicModel.ConvexDomain.affineSideParameter_interior_fibers, WP.Geometry.HyperbolicModel.ConvexDomain.affineSideParameter_vertex_fibers, WP.Geometry.HyperbolicModel.ConvexDomain.affineSideParameter_characteristic")
在同一 Γ、闭凸域 C、原 K 和原投影 qK 上，从同一个给定 retained e 及其原 characteristic 构造实际 K 的仿射边参数同胚。逐点识别边弧参数、原投影三角及准确内部和顶点纤维，完整保留原类型中的正常几何条件，不另取一个不相容的域模型。
:::

:::theorem "s2:hyp:paired-disk9:vertices" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.actual_vertex_projection_iff_eqvGen, WP.Geometry.HyperbolicModel.ConvexDomain.seamVertexClassesEquivActualVertex, WP.Geometry.HyperbolicModel.ConvexDomain.affineSideParameter_vertex_iff_eqvGen")
对原 incident tiles 的整个圆链接或实际半平面链接，证明受限链接链和真实共射线开面提升；用独立定义的交叉缝端生成关系准确识别原 qK 顶点纤维及相应商类，并在同一个仿射参数同胚上证明对应关系。物理边和投影环不被删除。
:::

:::theorem "s2:hyp:paired-disk9:paired" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.actualPartialMateMap_involutive, WP.Geometry.HyperbolicModel.ConvexDomain.actualStandardDiskHomeomorph_arc, WP.Geometry.HyperbolicModel.ConvexDomain.actualStandardDiskProjection_fiber_iff, WP.Geometry.HyperbolicModel.ConvexDomain.actualPairedDiskHomeomorph, WP.Geometry.HyperbolicModel.ConvexDomain.actualPairedDiskHomeomorph_vertex, WP.Geometry.HyperbolicModel.ConvexDomain.actualPairedDiskHomeomorph_characteristic")
在同一原 K、qK、给定 retained e 与原 characteristic 上，构造真实复平面标准圆盘的跨范数同胚和准确循环边参数。独立的有限侧缝反向关系经等价生成恰为原投影的全纤维，所得实际配边圆盘商同胚到原紧商 Q，顶点及整个圆盘的 characteristic 三角逐点相容；未配对物理标签保留。
:::

本批只给出同一原紧凸域对象的仿射边参数、真实顶点生成关系及独立有限配边圆盘商表示。不证明剪切重粘、标准 handles、通常 genus 或分类、一般整体定向与对偶性、完整 B、Gauss–Bonnet、WP 或 MAIN；不增加 Γ 正规、全上半平面面积有限或物理边界非空假设。

:::theorem "s2:hyp:finite-classification47:finite" (lean := "LeanEval.Topology.ClassificationOfSurfaces.FiniteCyclicPresentation.normalizeConnectedToCanonical, LeanEval.Topology.ClassificationOfSurfaces.FiniteCyclicPresentation.NormalizationResult.realizationHomeomorph, LeanEval.Topology.ClassificationOfSurfaces.FiniteCyclicPresentation.hasEvalRepresentative")
对实际有限曲面配边数据和连通性构造正规化结果、真实商空间同胚和球面／可定向／不可定向三分支。仅有限组合有效性和连通性为输入，不以期望分类或同胚为假设。
:::

:::theorem "s2:hyp:finite-classification47:realization" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.actualFiniteCyclicRealizationHomeomorph, WP.Geometry.HyperbolicModel.ConvexDomain.actualFiniteCyclicRealizationHomeomorph_mk")
把同一有限侧匹配的实际多边形实现同胚到原紧商Q，并逐点证明原投影的整个圆盘三角；保留给定e及原边参数配置。
:::

:::theorem "s2:hyp:finite-classification47:actual" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_hasEvalRepresentative")
对原紧凸商Q在正常几何前提及紧性下得到球面／可定向标准商／不可定向标准商三分支。最终类型不要求外加f或e；不识别通常genus、边界数或排除不可定向分支。
:::

本批只完成有限配边分类及其在同一原紧凸商Q上的实际识别与三分支；不宣称通常genus或crosscap排除、实际边界分量数、cusps/核心填充识别、完整B/GB/WP/MAIN。19 compiler runtime原值只记录精准Kernel拒绝，不计value PASS。

:::theorem "s2:hyp:oriented-boundary6:1" (lean := "WP.Topology.FiniteCyclicFaceOrientation.coherent_iff_oriented_counts, WP.Topology.FiniteCyclicFaceOrientation.p2_coherent_iff, WP.Topology.FiniteCyclicFaceOrientation.normalizationEquivalent_coherent_iff")
相干取向是原有限面字的整数系数条件，双向保持原P1/P2及共同细分/正规化链；新鲜边的符号计算在实际存储字上完成。
:::

:::theorem "s2:hyp:oriented-boundary6:2" (lean := "WP.Topology.FiniteCyclicFaceOrientation.matching_normalizer_noCrosscap, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_hasOrientableRepresentative")
从原mate字构造相干取向，作用于同一实际正规化和Q，排除nonOrientable并得到球面/可定向标准商二分支；最终只保留正常几何前提及紧性。
:::

:::theorem "s2:hyp:oriented-boundary6:3" (lean := "WP.Topology.CanonicalOrientableBoundary.actualCornerQuotientEquiv, WP.Topology.CanonicalOrientableBoundary.UniformMatching.eqvGen_closed, WP.Topology.CanonicalOrientableBoundary.geometricCornerEquiv")
从原canonical polygonalIdentifications的角点EqvGen得到Option(Fin b)并落实到标准商的真实几何角点；完整盘生成关系闭性/T2和同盘投影三角由原定理建立。
:::

:::theorem "s2:hyp:oriented-boundary6:4" (lean := "WP.Topology.CanonicalOrientableBoundary.freeSideHomeomorph, WP.Topology.CanonicalOrientableBoundary.freeSideComponentsEquiv, WP.Topology.CanonicalOrientableBoundary.freeSideComponents_card")
原标准可定向商的真实freeArc端点闭合和精确fibers，构造Fin b个AddCircle的自由边并之同胚及连通分量计数b；不把它搬到原Q的边界pair或通常genus。
:::

本批只完成相干取向/同Q排除crosscap二分支，以及标准可定向商的原角点与自由边圆周/分量计数。实际b到Q边界的pair运输、χ、usualgenus/cusps/B/MAIN仍OPEN；不含Euler3。

:::theorem "s2:hyp:euler5:1" (lean := "WP.Topology.CanonicalOrientableEuler.graphData, WP.Topology.CanonicalOrientableEuler.attachment, WP.Topology.CanonicalOrientableEuler.absoluteCW_card")
在原OrientableRel商上保留真实全圆图、Option(Fin b)角点和原特征映射，构造同一图的一盘附着及实际有限CW，细胞数b+1、2p+2b、1。
:::

:::theorem "s2:hyp:euler5:2" (lean := "WP.Topology.CanonicalOrientableEuler.model_homology_finite, WP.Topology.CanonicalOrientableEuler.model_homology_higher_zero, WP.Topology.CanonicalOrientableEuler.orientable_singular_euler")
对原canonical admissibility 1≤p或1≤b证明真实RationalHomology各维有限、3及以上为零，H0-H1+H2的finrank交错和为2-2p-b。
:::

:::theorem "s2:hyp:euler5:3" (lean := "WP.Topology.TrueSphereEuler.bigon_singular_euler, WP.Topology.TrueSphereEuler.bigon_not_orientable, WP.Topology.TrueSphereEuler.bigonSphereHomeomorph, WP.Topology.TrueSphereEuler.sphere_singular_euler")
先由真实二角形CW独立证明χ=2，排除所有admissible orientable标准商，再用旧相干分类得到实际Metric.sphere同胚及真实球面有限奇异同调与χ=2，无循环Euler依据。
:::

本批只证明原标准模型及真实Sphere的有限CW/真正有理奇异Euler，未把b/χ搬到原紧凸商Q，未完成通常genus或cusps/B/MAIN；不含后续BoundaryGenus5。


:::theorem "compact-b8-s2-hyp-actual-boundary-pair" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.actualQuotient_normalizer_boundary_pair, WP.Geometry.HyperbolicModel.ConvexDomain.compactConvex_hasBoundaryPairRepresentative")
在离散自由作用与正常紧致凸域条件下，同一实际Q与物理边界的标准pair。非紧B及WP/MAIN仍开放。
:::

:::theorem "compact-b8-s2-hyp-actual-geometric-genus" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.compactStandardPairModel, WP.Geometry.HyperbolicModel.ConvexDomain.compact_geometric_parameters_unique, WP.Geometry.HyperbolicModel.ConvexDomain.compact_geometric_bettiEuler")
在离散自由作用与正常紧致凸域条件下，几何genus与同一Q的整数Euler。非紧B及WP/MAIN仍开放。
:::

:::theorem "compact-b8-s2-hyp-compact-actual-b" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.compactBorderedGeometry, WP.Geometry.HyperbolicModel.ConvexDomain.compactBorderedGeometry_pair, WP.Geometry.HyperbolicModel.ConvexDomain.compact_actual_cusp_classes_empty, WP.Geometry.HyperbolicModel.ConvexDomain.compact_geometric_gauss_bonnet")
在离散自由作用与正常紧致凸域条件下，原B的同一对象共同实现。非紧B及WP/MAIN仍开放。
:::

:::theorem "compact-b8-s2-hyp-compact-actual-f" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.compactBorderedGeometry_finiteSurfaceCWModel")
在离散自由作用与正常紧致凸域条件下，原F在构造B上的实际实例。非紧B及WP/MAIN仍开放。
:::

CompactB8仅关闭正常紧致实际Q上的边界、几何genus、整数Euler及原B/F共同实现；非紧情形与WP/MAIN仍开放。


:::theorem "complete-finite-area11-s2-hyp-actual-cusp-push-in" (lean := "WP.Geometry.HyperbolicCusps.PushIn.actualCoreInteriorHomeomorph, WP.Geometry.HyperbolicCusps.PushIn.actualCoreInteriorHomeomorph_local")
在离散自由作用、有限面积及complete ambient分支的正常条件下，原有限面积商到同深度core内部的push-in。proper C、moduli、DM/WP/MAIN仍开放。
:::

:::theorem "complete-finite-area11-s2-hyp-actual-core-matching" (lean := "WP.Geometry.HyperbolicDirichlet.CoreMatching.exists_actualCoreFiniteMatching, WP.Geometry.HyperbolicDirichlet.CoreMatching.coreMatchingQuotientHomeomorph_atlasBoundary")
在离散自由作用、有限面积及complete ambient分支的正常条件下，实际core完整边界配对与原商识别。proper C、moduli、DM/WP/MAIN仍开放。
:::

:::theorem "complete-finite-area11-s2-hyp-complete-geometric-type" (lean := "WP.Geometry.HyperbolicModel.CompleteFiniteType.finiteTypeHomeomorph, WP.Geometry.HyperbolicModel.CompleteFiniteType.core_pair_parameters_unique, WP.Geometry.HyperbolicModel.CompleteFiniteType.geometric_euler")
在离散自由作用、有限面积及complete ambient分支的正常条件下，原完整商的真正标准有限型。proper C、moduli、DM/WP/MAIN仍开放。
:::

:::theorem "complete-finite-area11-s2-hyp-complete-actual-b-f" (lean := "WP.Geometry.HyperbolicModel.CompleteFiniteType.completeBorderedGeometry, WP.Geometry.HyperbolicModel.CompleteFiniteType.completeFiniteSurfaceCWModel, WP.Geometry.HyperbolicModel.CompleteFiniteType.completeFiniteSurfaceCWModel_inclusion")
在离散自由作用、有限面积及complete ambient分支的正常条件下，完整有限面积原B/F共同实现。proper C、moduli、DM/WP/MAIN仍开放。
:::

:::theorem "complete-finite-area11-s2-hyp-complete-geometric-primitive-count" (lean := "WP.Geometry.HyperbolicModel.CompleteFiniteType.identityDoubling, WP.Geometry.HyperbolicModel.CompleteFiniteType.uniform_geometric_primitive_count")
在离散自由作用、有限面积及complete ambient分支的正常条件下，在已证空物理边界的同一complete B上构造原identity D及实际packing，并实际实例化原bounded\_primitive\_count，C先于group/metric选取，normal几何2g-2+n。。proper C、moduli、DM/WP/MAIN仍开放。
:::

CompleteFiniteArea11仅覆盖同一Γ及同一实际深度上的完整ambient分支B/F共同实现；proper C与moduli、DM/WP/MAIN仍开放。



:::theorem "s2:hyp:finite-cut12:1" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.liftLines_locallyFinite, WP.Geometry.HyperbolicModel.FiniteCut.componentOrbitHomeomorph_project, WP.Geometry.HyperbolicModel.FiniteCut.pieceDomain_frontier_volume_zero")
Actual locally finite disjoint lifts and the original same-piece orbit map.
:::

:::theorem "s2:hyp:finite-cut12:2" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.pieceDomain_geometry, WP.Geometry.HyperbolicModel.FiniteCut.interiorComponentOrbitHomeomorph")
The same closure has the original geodesic convexity, interior and full local boundary predicates.
:::

:::theorem "s2:hyp:finite-cut12:3" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.cutLiftPrimitiveAxis, WP.Geometry.HyperbolicModel.FiniteCut.finite_cut_boundary_count_le, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutSideEmbedding_circle")
Actual eight-field primitive axes give pointwise original-period circles and the physical component bound.
:::

:::theorem "s2:hyp:finite-cut12:4" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finiteCutQuotientSurface, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutAxis, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutTrace_ambient, WP.Geometry.HyperbolicModel.FiniteCut.empty_cut_canonical_area")
Derived piece area constructs the same intrinsic quotient record and real class/axis/period/trace triangles, including the empty cut.
:::

Same original Δ,F,z,U,Γ\_U,C\_U and quotient maps; original ambient hf only where present. No whole Γ\_U finite-area premise, PrimitiveGeometry.short, finite-type core/cusps, genus/Euler/GaussBonnet, B/D/F, DM/WP/MAIN conclusion.



:::theorem "s2:hyp:finite-cut-geometry9:1" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finite_finiteCut_short_classes, WP.Geometry.HyperbolicModel.FiniteCut.primitiveGeometryOfFiniteCut, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutPrimitiveGeometry_short, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutPrimitiveGeometry_ambient_trace")
The original same quotient has the full primitive geometry record, exact finite short classes and actual ambient trace triangle; no uniform paper bound is inferred.
:::

:::theorem "s2:hyp:finite-cut-geometry9:2" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finite_finiteCutCuspClasses, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutCusp_count_le, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutCuspTailHomeomorph, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutCuspTail_ambient_project")
Actual intrinsic parabolic classes inject into the original ambient classes; the finite count and full unbounded closed tail homeomorphism retain the same quotient/projection.
:::

:::theorem "s2:hyp:finite-cut-geometry9:3" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.closedPieceAmbientMap_compact_preimage, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutCompactCore_compact, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutCompactCore_tail_cover, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutCompactCore_finite_tail_exhaustion")
Entire compact-preimage control proves a genuine compact core on the same quotient and covers its complement by finitely many actual full cusp tails.
:::

Same actual discrete/free Δ, original ambient hf where stated, finite primitive-geodesic cut F with full simple/disjoint hypotheses, z not on the cut, original U/Γ\_U/C\_U and the same Q. Every original full type and ordinary local/compact-K hypothesis remains unchanged. Proved jointly here: same-Q full primitive geometry/finite short spectrum, finite intrinsic cusp classes/true closed tails and genuine compact core with finite-tail complement cover. No uniform paper count, finite CW/retraction/mixed scope, usual genus/Euler/GB, B/D/F or MAIN.



:::theorem "s2:hyp:core-geometry13:1" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finiteCutCoreStrongDeformation, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutCoreHomotopyEquiv, WP.Geometry.HyperbolicModel.FiniteCut.finiteCut_sameCompactCore_homotopy")
The original inclusion and the actual endpoint give the full strong deformation retraction and homotopy equivalence for the same compact core and original quotient.
:::

:::theorem "s2:hyp:core-geometry13:2" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finiteCutMixedCoreProjection_fiber, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutMixedCoreLift_mixed_inequalities, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutMixedCoreLift_frontier_finite_curves")
The actual Dirichlet projection has its full original orbit fibers; finite mixed inequalities and genuine seam, physical-line and signed horocycle curves cover the entire original frontier.
:::

:::theorem "s2:hyp:core-geometry13:3" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finiteCutAreaClosedTail_eq_periodStrip, WP.Geometry.HyperbolicModel.FiniteCut.finiteCut_core_area_decomposition, WP.Geometry.HyperbolicModel.FiniteCut.finiteCut_core_area_decomposition_toReal")
The complete same-depth signed cusp cylinder and its original horocycle supply the exact finite same-Q core-area decomposition, including the real-valued formula.
:::

:::theorem "s2:hyp:core-geometry13:4" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finiteCutInteriorCoreCenter_mem_component, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutInteriorCoreCenter_in_core, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutInteriorCoreCenter_clipped_high_facets, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutInteriorCoreCenter_Q_project")
The original deformation preserves the open component; its endpoint supplies an actual center in that component at the same core depth, and the original generic attained-height/high-facet results give every retained high comparison.
:::

The same original discrete/free ambient Delta, finite actual primitive cuts F, ordinary z in cutOpen, ambient Delta finite area hf, and the exact simple/disjoint hypotheses remain where the original full types use them. The subgroup Gamma\_U, component C\_U, original Q, depth e and compact K remain unchanged; no whole Gamma\_U finite area, supplied retraction, chosen core center or B/CW premise is added. Proved source scope is the same-core retraction/mixed geometry/cusp-area/interior-center package. Actual finite CW, exact arcs/incidence or edge matching, usual genus, integer Euler/Gauss-Bonnet, B/D/F, uniform numerical proper G2 and DM/WP/MAIN remain open.


Polygon15

:::theorem "s2:hyp:polygon15:1" (lean := "WP.Geometry.RelativeSupportingHalfplanes.eq_inter_finite_halfspaces_of_relative_frontier, WP.Geometry.HyperbolicGaussBonnet.klein_image_eq_finite_supporting_halfplanes, WP.Geometry.HyperbolicDirichlet.exists_dirichlet_high_tail_strict_facets_at_depth")
保留原相对闭性、同一有限族及严格中心条件；Klein传输与同深度高尾严格性只在原完整类型条件下使用。
:::

:::theorem "s2:hyp:polygon15:2" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.relative_closed_cusp_meets_domain_iff_core, WP.Geometry.HyperbolicModel.FiniteCut.relativeMeetingPrimitiveMatrices_finite, WP.Geometry.HyperbolicModel.FiniteCut.exists_relative_finiteCut_compact_low_cusp_cover")
在同一C、Gamma\_U、深度与原切割下，保留cusp/core交叉识别、有限meeting lifts及紧低区覆盖。
:::

:::theorem "s2:hyp:polygon15:3" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.exists_relative_finite_supporting_halfplanes, WP.Geometry.HyperbolicModel.FiniteCut.volume_relativeFiniteCutDomain_eq_actualQ, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_finite_vertex_hull")
同一实际Dirichlet域的有限支撑、实际Q面积识别及含finite和ideal顶点的有限凸包保留原前提。
:::

:::theorem "s2:hyp:polygon15:4" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.exists_cyclic_original_support_labels, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_strict_cycle, WP.Geometry.HyperbolicModel.FiniteCut.kleinComparisonAffine_center_strict")
原支撑标签和真实finite/ideal顶点组成严格循环；不据此宣称side gluing、Jordan特征填充、CW或B/D/F完成。
:::

保留同一原始离散自由ambient Delta、原有限切割F、C/Gamma\_U、实际深度与所有原完整类型中的正常数学条件；不添加整体Gamma\_U有限面积、边粘合、Jordan、CW或B/D/F假设。 actual inverse Gamma seam mates and complete quotient fibres；physical free boundary identification and original side gluing；actual truncated Jordan characteristic disk and same-core finite CW；usual genus/integer Euler/Gauss-Bonnet/B/D/F/uniform G2；DM/WP/MAIN and Stage2 completion仍开放。


BoundaryPair26

:::theorem "s2:hyp:boundarypair26:1" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_side_classification, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_side_mates, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_side_parameters")
同一实际闭域的physical/seam分类、inverse mates、端点交换与真实projective interval参数，保留原有限与ideal端点范围。
:::

:::theorem "s2:hyp:boundarypair26:2" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_stratified_point_fibers, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_local_fans, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_gluing_presentation, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_topological_gluing")
同一实际quotient投影的完整点纤维、real local fan和边生成关系共同落实到原构造topological homeomorphism。
:::

:::theorem "s2:hyp:boundarypair26:3" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.relative_physical_closed_chord_subset, WP.Geometry.HyperbolicModel.FiniteCut.relative_physical_cycle_finite_vertices, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_side_classification_finite_physical_vertices")
使用原ambient Δ有限面积和同一紧core lift，证明任意原cycle的physical整闭边均为real并有有限端点；不声称所有seam端点有限。
:::

:::theorem "s2:hyp:boundarypair26:4" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.realMarkedSideImage_eq_boundary, WP.Geometry.HyperbolicModel.ConvexDomain.realKleinSideGluingHomeomorph_mem_marked_boundary, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_physical_boundary_pair")
独立side-index标记的整闭边投影恰为原physical boundary；同一个既有homeomorphism成为该physical pair的识别，保留原代表三角与同cycle参数。
:::

保留同Δ/F/z/hz/U、ΓU/CU、Q/e/Ke及完整u/v、原simple/disjoint与ambient Δ有限面积条件；不改为ΓU有限面积，不添加所求fiber、pair、CW或genus假设。 whole ΓU有限面积；truncated Jordan特征盘或finite CW；usual genus/Euler/Gauss-Bonnet/B/D/F与uniform G2；DM/WP/MAIN与Stage2完成仍开放。


CoreRealization43

:::theorem "s2:hyp:core43:1" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finiteCutDepthPairHomeomorph_boundary_fixed, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_joint_truncated_core_geometry, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_boundary_circle")
在原Q/e/Ke上运输实际深度与physical pair，构造同一小深度的真实截断几何与完整frontier circle。
:::

:::theorem "s2:hyp:core43:2" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_jordan_disk, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_finite_cw, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_cellular_euler")
原Ke得到实际Jordan特征盘、恰一张2-cell的有限CW及胞腔有理Betti–Euler识别；保留H2项。
:::

:::theorem "s2:hyp:core43:3" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_relative_matching_pair, WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels.exists_actual_relative_free_boundary_labels, WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels.markedBoundaryComponents")
同一Ke的matching quotient落实为几何pair；全部physical与canonical cusp圆及其component labels共同识别同一marked boundary。
:::

:::theorem "s2:hyp:core43:4" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.CuspPush.exists_original_neck_push, WP.Geometry.HyperbolicModel.FiniteCut.CuspPush.pair_cusp_deletion, WP.Geometry.HyperbolicModel.FiniteCut.CuspPush.exists_actual_standard_cusp_deletion")
将原wholeQ上的真实restricted cusp push与同一个marked geometric pair合成，得到恰删除cusp-labelled boundary components的标准模型。
:::

保留同Δ/F/z/hz、ΓU/CU、原Q/e/Ke及完整u/v；保留原simple/disjoint与ambient Δ有限面积。全部所需实际构造由原43源提供，不添加所求disk/CW/model/识别前提。 whole ΓU有限面积；B/D/F全交付与Gauss–Bonnet；NamedFold joint import；完整Freudenthal ends等价；Ke intrinsic ambient atlas/AHT；DM/WP/MAIN与Stage2完成仍开放。


OriginalBD45

:::theorem "s2:hyp:originalbd45:1" (lean := "WP.Geometry.HyperbolicModel.ConvexDomain.wallDoubleEquiv, WP.Geometry.HyperbolicModel.ConvexDomain.wallDoubleEquiv_measurePreserving, WP.Geometry.HyperbolicModel.FiniteCut.exists_actual_finiteCut_even_area")
实际反射生成与全metric double/cross-seam构造、完整商面积与同一canonical copy pushforward；空physical分支仍同E单copy。
:::

:::theorem "s2:hyp:originalbd45:2" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finiteCutEvenIncludePoint_isometry, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutEvenIncludePrimitive_length, WP.Geometry.HyperbolicModel.FiniteCut.finiteCutEvenIncludePrimitive_trace")
同Q/GQ与同S/GS上的实际P/I、完整point/primitive投影与whole trace三角，保正常ambient Delta有限面积。
:::

:::theorem "s2:hyp:originalbd45:3" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.finiteCutEven_double_euler, WP.Geometry.HyperbolicModel.FiniteCut.actual_finiteCut_gauss_bonnet_joint, WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD.geometricGenus_euler")
同double实际native open cover及同调推导原H0-H1+H2 Euler；保H2，并与同wholeQ真实几何genus和独立GB识别。
:::

:::theorem "s2:hyp:originalbd45:4" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD.borderedGeometry, WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD.doublingClassics, WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD.doublingClassics_project_and_trace")
原B9 borderedGeometry与原D11 doublingClassics以同Q/GQ/Ke/S/GS/P/I共同构造；empty/nonempty两分支保真，不声称全族G/H/A/T或MAIN。
:::

同Delta/F/z/hz、Q/GQ/Ke与S/GS/P/I；原discrete/free、finite simple/disjoint F、ambient Delta有限面积，独立u/v/let/notation不变。保H2；空physical同E、same point inclusion和single-copy面积/Euler。

:::theorem "s2:topo27:original-cw" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.CWCount.finiteSurfaceCWModel, WP.Geometry.HyperbolicModel.FiniteCut.CWCount.surfaceCellularEulerClassics, WP.Geometry.HyperbolicModel.FiniteCut.CWCount.original_joint_data")
在原正常finite-cut输入上构造FiniteSurfaceCWModel与SurfaceCellularEulerClassics，保原Ke/Q、B/D及逐点/primitive共同数据，Euler保H0/H1/H2。 已实现范围：原Ke上的真实CW、carrier/characteristic/顶点边参数与原模型相容；对每个原FiniteSurfaceCWModel的三项cell Euler等于原Betti Euler与负Euler；原B/D/CW与primitive/point/short数据在同一实际Q上共同实现 保留OPEN：同全(g,n,L)几何族G/H与WP测度尚未实现；不将固定实际B/D/F/E共同构造提升为全族G/H/A/T或MAIN完成
:::

:::theorem "s2:topo27:actual-marked-cut" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut.cutData, WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut.cut_stable, WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut.cut_euler, WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut.cut_connected")
对原injective/simple/disjoint有序κ和原全cusp标记β，构造同实际components/几何genus/cuspVertex/half-side labels的四字段cutData，并证明cut\_stable、cut\_euler、cut\_connected。 已实现范围：原BoundaryRealization/IntrinsicPiece/Region与same-image completion提供同P/Region的实际支撑；同SΔ与几何genus，真实components、全cusp fibers与全有标half-side fibers保留；由实际canonical面积分割及closed support cover推三条件，保loops/parallel/k=0/n=0 保留OPEN：同G/H的AmbientRealization、真实T.cut/orbitMem识别及全族CutComponentRealization未装配；twoCusp/pantsType/cut\_completion、planarSide/可测性仍OPEN；三条件与StableCutData.Valid形状相符，但两独立分支尚无正式组合声明；本数据不添加
:::

:::theorem "s2:topo27:natural-chain-metric" (lean := "WP.Geometry.HyperbolicModel.FiniteCut.MetricRegluing.chainEDist_eq_ambient, WP.Geometry.HyperbolicModel.FiniteCut.MetricRegluing.chainMetric_topology, WP.Geometry.HyperbolicModel.FiniteCut.MetricRegluing.regluingIsometry")
保原PairStep/EqvGen和实际ambient fiber分类，在原Reglued商拓扑上用独立有限Walk成本inf构造chainMetric，证明与ambient距离相等并得到底层即原regluingHomeomorph的自然regluingIsometry。 已实现范围：同whole pieces与原edge/axis参数的opposite-circle PairStep真实fiber iff，非定义为ambient kernel；真实geodesic分段及orbit ε-witness给独立finite-walk上界，配合下界才得距离相等；自然isometry保旧homeomorphism的整个toEquiv；片只全局1-Lipschitz与局部isometry 保留OPEN：不宣称片全局等距嵌入；canonical面积分割不等于另一个quotient measure运输定理；规定marked-boundary延拓/统一orientation/isotopy以及任意admissible record realization仍OPEN
:::

:::theorem "s2:topo27:stable-record-finiteness" (lean := "WP.Combinatorics.StableCutData.raw_finite, WP.Combinatorics.StableCutData.classEquiv, WP.Combinatorics.StableCutData.rawClasses_finite")
对任意自然数g,n,r，原Stable/ConnectedWithin univ/Euler三条件的完整四字段record Raw g n r有限，整record与bounded Code等价，并证明原固定cusp/edge标签、vertex relabelling/逐edge flip的Isomorphism商有限。 已实现范围：原完整record无丢字段地编码，保原genus上界g+complexity g n；原固定cusp/edge labels的Isomorphism关系与其quotient保持原式；允许原k/r=0、loops、parallel edges与空cusp标记；不稳定g/n时Raw为空 保留OPEN：不是orientation-preserving MCG orbit分类；未实现MCG action/orbitMem partition/cut\_classifies；不证明每个admissible record的essential/distinct/geodesic realization或cut\_realizes；不添加连接实际marked cut与本独立record分支的Lean包装，不扩大为genus≤g/全r合并/unordered edge商
:::

{blueprint_graph}
