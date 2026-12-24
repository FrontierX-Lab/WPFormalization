import Papers.WP.Proof.Geometry.ActualCoreAmbientBoundary.Lines
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.AxisClass

/-! Actual primitive traces in two convex source domains cannot cross when
the projected interiors are disjoint. Coincident ambient classes are allowed
and later deduplicated as edges; formal native sides are not identified. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.ActualTupleCut
open Set WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge Axial ConvexDomain

theorem primitive_traces_disjoint_of_projected_convex_interiors
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (C D : Set ℍ) (hC : GeodesicallyConvex C) (hD : GeodesicallyConvex D)
    (hCI : (interior C).Nonempty) (hDI : (interior D).Nonempty)
    (hdis : Disjoint (OrbitSurface.projection Delta '' interior C)
      (OrbitSurface.projection Delta '' interior D))
    (u v : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis⊆C) (hv : range v.axis⊆D)
    (hne : Classes.classOf Delta u≠Classes.classOf Delta v) :
    Disjoint (Classes.trace Delta (Classes.classOf Delta u))
      (Classes.trace Delta (Classes.classOf Delta v)) := by
  rw [Classes.trace_classOf,Classes.trace_classOf]
  apply Set.disjoint_left.mpr
  rintro p ⟨x,⟨r,rfl⟩,hr⟩ ⟨y,⟨t,rfl⟩,ht⟩
  obtain ⟨a,ha⟩:=(OrbitSurface.projection_eq_iff Delta _ _).mp (ht.trans hr.symm)
  let A : SL(2,ℝ):=a
  let E : Set ℍ:=(fun x : ℍ=>A⁻¹ • x) ⁻¹' D
  have hE : GeodesicallyConvex E:=geodesicallyConvex_smul_preimage D hD A⁻¹
  have hpre : interior E=(fun x : ℍ=>A⁻¹ • x) ⁻¹' interior D:=
    BoundaryPrimitive.smul_preimage_interior A⁻¹ D
  have hEI : (interior E).Nonempty := by
    obtain ⟨o,ho⟩:=hDI
    refine ⟨A • o,?_⟩
    rw [hpre]
    simpa only [Set.mem_preimage,inv_smul_smul] using ho
  have hCE : Disjoint (interior C) (interior E) := by
    apply Set.disjoint_left.mpr
    intro q hqC hqE
    have hqD : A⁻¹ • q∈interior D := by
      rw [hpre] at hqE
      exact hqE
    apply Set.disjoint_left.mp hdis ⟨q,hqC,rfl⟩
    refine ⟨A⁻¹ • q,hqD,?_⟩
    exact OrbitSurface.projection_smul Delta a⁻¹ q
  let g:=(deckEquiv Delta).symm u.deck
  let k:=(deckEquiv Delta).symm v.deck
  have hdu : u.deck=deckEquiv Delta g:=((deckEquiv Delta).apply_symm_apply u.deck).symm
  have hdv : v.deck=deckEquiv Delta k:=((deckEquiv Delta).apply_symm_apply v.deck).symm
  have hg:=representedAxis_hyperbolic Delta u g hdu
  have hk:=representedAxis_hyperbolic Delta v k hdv
  let P:=Classification.conjugator g hg
  let Q:=Classification.conjugator k hk
  have hru : range u.axis=range (conjugateAxis P):=representedAxis_range_eq Delta u g hg hdu
  have hrv : range v.axis=range (conjugateAxis Q):=representedAxis_range_eq Delta v k hk hdv
  have hP : range (conjugateAxis P)⊆C:=hru ▸ hu
  have hAQ : range (conjugateAxis (A*Q))⊆E := by
    rintro q ⟨w,rfl⟩
    change A⁻¹ • ((A*Q) • axis w)∈D
    have hw:=hv (hrv.symm ▸ mem_range_self w)
    simpa only [mul_smul,inv_smul_smul,conjugateAxis] using hw
  obtain ⟨r',hr'⟩:=hru ▸ mem_range_self (f:=u.axis) r
  obtain ⟨t',ht'⟩:=hrv ▸ mem_range_self (f:=v.axis) t
  have hcontact : conjugateAxis (A*Q) t'=conjugateAxis P r' := by
    have hh : a • conjugateAxis Q t'=conjugateAxis P r' := by
      rw [hr',ht']
      exact ha
    simpa only [conjugateAxis,mul_smul,A,Subgroup.smul_def] using hh
  have heq:=CoreAmbientBoundary.lines_eq_of_disjoint_interiors C E hC hE hCI hEI hCE
    P (A*Q) hP hAQ r' t' hcontact
  apply hne
  apply CoreAmbientCut.class_eq_of_translated_axis Delta u v a
  intro q hq
  obtain ⟨w,hw⟩:=hrv ▸ hq
  rw [hru,heq]
  refine ⟨w,?_⟩
  simpa only [conjugateAxis,mul_smul,A,Subgroup.smul_def] using
    congrArg (fun y : ℍ=>a • y) hw

end WP.V5.Stage1.ActualTupleCut
