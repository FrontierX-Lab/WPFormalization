import Papers.WP.Proof.Local.WeilPetersson.RawFricke.GeometricMarkingOrbitBorel
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.ActualFiniteTypeRepresentations
import Papers.WP.Proof.Local.BorderedSource.OriginalPSLQuotientMaps

/-! The ordinary topological type of a complete represented quotient is
detected by analytic sets, and the countable finite-type catalogue makes
each such class Borel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel.CompleteFiniteType

variable (R : CofiniteSurfaceGroup)

private abbrev PlaneMaps := C(ℍ,ℍ) × C(ℍ,ℍ)

private def PlaneEquivariance (sigma rho : Representation R) (a : MulAut (Deck R.val))
    (H : ℍ ≃ₜ ℍ) : Prop :=
  ∀ (b : Deck R.val) (z : ℍ), H (sigma.hom b • z) = rho.hom (a b) • H z

private def PlainPlaneWitness (sigma : Representation R) (a : MulAut (Deck R.val))
    (x : Representation R × PlaneMaps) : Prop :=
  (∀ z : ℍ, x.2.2 (x.2.1 z) = z) ∧
  (∀ z : ℍ, x.2.1 (x.2.2 z) = z) ∧
  ∀ (b : Deck R.val) z, x.2.1 (sigma.hom b • z) = x.1.hom (a b) • x.2.1 z

private theorem isClosed_plainPlaneWitness (sigma : Representation R) (a : MulAut (Deck R.val)) :
    IsClosed {x : Representation R × PlaneMaps | PlainPlaneWitness R sigma a x} := by
  unfold PlainPlaneWitness
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun z => isClosed_eq ?_ continuous_const).inter
    ((isClosed_iInter fun z => isClosed_eq ?_ continuous_const).inter
      (isClosed_iInter fun b => isClosed_iInter fun z => isClosed_eq ?_ ?_))
  · fun_prop
  · fun_prop
  · fun_prop
  · have hb := (continuous_representation_evaluation R (a b)).comp
      (continuous_fst : Continuous (Prod.fst : Representation R × PlaneMaps → Representation R))
    have hz : Continuous (fun x : Representation R × PlaneMaps => x.2.1 z) := by fun_prop
    exact hb.smul hz

private theorem exists_plainPlaneWitness_iff (sigma rho : Representation R) (a : MulAut (Deck R.val)) :
    (∃ w : PlaneMaps, PlainPlaneWitness R sigma a (rho,w)) ↔
      ∃ H : ℍ ≃ₜ ℍ, PlaneEquivariance R sigma rho a H := by
  constructor
  · rintro ⟨⟨f,g⟩,hgf,hfg,h⟩
    exact ⟨⟨⟨f,g,hgf,hfg⟩,f.continuous,g.continuous⟩,h⟩
  · rintro ⟨H,h⟩
    exact ⟨(⟨H,H.continuous⟩,⟨H.symm,H.symm.continuous⟩),H.symm_apply_apply,
      H.apply_symm_apply,h⟩

private theorem analyticSet_planeEquivariance (sigma : Representation R)
    (a : MulAut (Deck R.val)) :
    AnalyticSet {rho | ∃ H : ℍ ≃ₜ ℍ, PlaneEquivariance R sigma rho a H} := by
  let : PolishSpace (Representation R) := representation_polishSpace R
  let : PolishSpace (C(ℍ,ℍ)) := inferInstance
  have he : {rho | ∃ H : ℍ ≃ₜ ℍ, PlaneEquivariance R sigma rho a H} =
      Prod.fst '' {x : Representation R × PlaneMaps | PlainPlaneWitness R sigma a x} := by
    ext rho
    constructor
    · intro h
      obtain ⟨w,hw⟩ := (exists_plainPlaneWitness_iff R sigma rho a).mpr h
      exact ⟨(rho,w),hw,rfl⟩
    · rintro ⟨⟨rho,w⟩,hw,rfl⟩
      exact (exists_plainPlaneWitness_iff R sigma rho a).mp ⟨w,hw⟩
  rw [he]
  exact (isClosed_plainPlaneWitness R sigma a).analyticSet.image_of_continuous continuous_fst

/-- The actual faithful discrete representations whose complete quotient
is homeomorphic to the represented quotient of the fixed reference point. -/
def representedQuotientType (sigma : FaithfulDiscreteRepresentation R) : Set (Representation R) :=
  {rho | ∃ hrho : rho ∈ faithfulDiscreteLocus R,
    Nonempty (OrbitSurface (representedSurface R sigma) ≃ₜ
      OrbitSurface (representedSurface R ⟨rho,hrho⟩))}

private theorem representedQuotientType_iff_plane (sigma : FaithfulDiscreteRepresentation R)
    (rho : Representation R) :
    rho ∈ representedQuotientType R sigma ↔
      rho ∈ faithfulDiscreteLocus R ∧
      ∃ (a : MulAut (Deck R.val)) (H : ℍ ≃ₜ ℍ), PlaneEquivariance R sigma.val rho a H := by
  constructor
  · rintro ⟨hrho,⟨h⟩⟩
    let S := representedSurface R sigma
    let T := representedSurface R ⟨rho,hrho⟩
    let u := representedDeckEquiv R sigma
    let v := representedDeckEquiv R ⟨rho,hrho⟩
    obtain ⟨F,A,_,hA⟩ := exists_original_PSL_quotient_homeomorph_lift S T h
    let a := u.trans (A.trans v.symm)
    refine ⟨hrho,a,F,fun b z => ?_⟩
    have h := hA (u b) z
    have hEq : v (a b) = A (u b) := v.apply_symm_apply _
    change F ((u b : PSL2) • z) = (v (a b) : PSL2) • F z
    rw [hEq]
    exact h
  · rintro ⟨hrho,a,F,hF⟩
    let S := representedSurface R sigma
    let T := representedSurface R ⟨rho,hrho⟩
    let u := representedDeckEquiv R sigma
    let v := representedDeckEquiv R ⟨rho,hrho⟩
    let e := u.symm.trans (a.trans v)
    have hE (b : Deck S) (z : ℍ) : F ((b : PSL2) • z) = (e b : PSL2) • F z := by
      have h := hF (u.symm b) z
      change F ((u (u.symm b) : PSL2) • z) = (e b : PSL2) • F z at h
      rwa [u.apply_symm_apply] at h
    obtain ⟨H,_⟩ := exists_original_PSL_quotient_homeomorph_of_equivariant S T F e hE
    exact ⟨hrho,⟨H⟩⟩

/-- Each same-topological-type class is analytic by countably many original
deck identifications and an actual equivariant plane homeomorphism witness. -/
theorem analyticSet_representedQuotientType (sigma : FaithfulDiscreteRepresentation R) :
    AnalyticSet (representedQuotientType R sigma) := by
  let : PolishSpace (Representation R) := representation_polishSpace R
  let : Countable (MulAut (Deck R.val)) := countable_source_automorphisms R
  have he : representedQuotientType R sigma = faithfulDiscreteLocus R ∩
      ⋃ a : MulAut (Deck R.val), {rho | ∃ H : ℍ ≃ₜ ℍ, PlaneEquivariance R sigma.val rho a H} := by
    ext rho
    rw [representedQuotientType_iff_plane,mem_inter_iff,mem_iUnion]
    rfl
  rw [he]
  exact analytic_inter_representation R (measurableSet_faithfulDiscreteLocus R).analyticSet
    (AnalyticSet.iUnion fun a => analyticSet_planeEquivariance R sigma.val a)

/-- The topological type of any actual represented complete quotient is
a Borel class. Its relative complement is a countable union of analytic
classes, using the actual finite-type models of finitely generated cores. -/
theorem measurableSet_representedQuotientType (sigma : FaithfulDiscreteRepresentation R) :
    MeasurableSet (representedQuotientType R sigma) := by
  let : PolishSpace (Representation R) := representation_polishSpace R
  let I := {i : ℕ × ℕ // ∃ rho : FaithfulDiscreteRepresentation R,
    Nonempty (OrbitSurface (representedSurface R rho) ≃ₜ finiteTypeModel i.1 i.2)}
  let rep (i : I) := i.property.choose
  let J := {i : I // (rep i).val ∉ representedQuotientType R sigma}
  let B := faithfulDiscreteLocus R
  have hEq : (representedQuotientType R sigma)ᶜ =
      Bᶜ ∪ ⋃ i : J, representedQuotientType R (rep i.val) := by
    ext rho
    constructor
    · intro hNot
      by_cases hrho : rho ∈ B
      · let r : FaithfulDiscreteRepresentation R := ⟨rho,hrho⟩
        obtain ⟨g,b,⟨hType⟩⟩ := exists_actual_finite_type_representation R r
        let i : I := ⟨(g,b),r,⟨hType⟩⟩
        obtain ⟨hRep⟩ := i.property.choose_spec
        let h := hRep.trans hType.symm
        have hNotRep : (rep i).val ∉ representedQuotientType R sigma := by
          rintro ⟨hi,⟨hSig⟩⟩
          exact hNot ⟨hrho,⟨hSig.trans h⟩⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨i,hNotRep⟩,hrho,⟨h⟩⟩)
      · exact Or.inl hrho
    · rintro (hNot | hSome) ⟨hrho,⟨H⟩⟩
      · exact hNot hrho
      · obtain ⟨i,hi,⟨h⟩⟩ := mem_iUnion.mp hSome
        exact i.property ⟨(rep i.val).property,⟨H.trans h.symm⟩⟩
  have hAnti : AnalyticSet ((representedQuotientType R sigma)ᶜ) := by
    rw [hEq]
    have hB : AnalyticSet Bᶜ := (measurableSet_faithfulDiscreteLocus R).compl.analyticSet
    let V : Option J → Set (Representation R)
      | none => Bᶜ
      | some i => representedQuotientType R (rep i.val)
    have hV (i : Option J) : AnalyticSet (V i) := by
      cases i with
      | none => exact hB
      | some j => exact analyticSet_representedQuotientType R (rep j.val)
    have hUnion : (⋃ i, V i) = Bᶜ ∪ ⋃ i : J, representedQuotientType R (rep i.val) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        cases i with
        | none => exact Or.inl hi
        | some i => exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
      · rintro (hx | hx)
        · exact mem_iUnion.mpr ⟨none,hx⟩
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          exact mem_iUnion.mpr ⟨some i,hi⟩
    exact hUnion ▸ AnalyticSet.iUnion hV
  exact (analyticSet_representedQuotientType R sigma).measurableSet_of_compl hAnti

end WP.V5.Local.BorderedSource
