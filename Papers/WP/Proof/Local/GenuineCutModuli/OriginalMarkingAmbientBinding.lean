import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCofiniteMarking
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceWindow
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy
import Papers.WP.Proof.Local.SupportConjugation.Words

/-! The original marked WP source gives a literal real-plane marking
into the same physical quotient in which the original cut is recorded. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Spectral.ConjugateExponentProof WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (psl_smul_isotopicToIdentity)
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- Two jointly continuous original orientation-preserving markings compose
with their exact two-sided isotopies. -/
theorem original_marking_composition_isotopic (F G₀ : ℍ ≃ₜ ℍ)
    (hF : IsotopicToIdentity F) (hTarget : IsotopicToIdentity G₀) : IsotopicToIdentity (F.trans G₀) := by
  obtain ⟨G,hG₀,hG₁,hG,hGi⟩ := hF
  obtain ⟨K,hK₀,hK₁,hK,hKi⟩ := hTarget
  refine ⟨fun t => (G t).trans (K t),?_,?_,?_,?_⟩
  · change (G ⟨0,by norm_num⟩).trans (K ⟨0,by norm_num⟩) = Homeomorph.refl ℍ
    rw [hG₀,hK₀]
    rfl
  · change (G ⟨1,by norm_num⟩).trans (K ⟨1,by norm_num⟩) = F.trans G₀
    rw [hG₁,hK₁]
  · exact hK.comp (continuous_fst.prodMk hG)
  · exact hGi.comp (continuous_fst.prodMk hKi)

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n : ℕ} (hg : Stable g n)
local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral

include W₀ in
/-- The canonical original ambient model has the literal geometric deck
marking of the marked WP point, with its original positive cusp labels. -/
theorem exists_original_ambient_deck_marking (ρ : FN.MarkedRepresentation P) :
    let X := (S).moduli (toUnmarkedClass ρ)
    let Λ := SB.group g n hg X
    let Q := ((S).sourceCusps X).peripheral
    ∃ (T : PSL2) (f : Deck R ≃* Deck Λ) (F : ℍ ≃ₜ ℍ), IsotopicToIdentity F ∧
      (∀ d : Deck R, (f d : PSL2) = T*ρ.val.hom d*T⁻¹) ∧
      (∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z) ∧
      (∀ d : Deck R, IsAxial (f d : PSL2) ↔ IsAxial (d : PSL2)) ∧
      (∀ j : Fin n, ∃ d : Deck Λ, f ((P).generator j) = d*(Q.generator j)*d⁻¹) := by
  dsimp only
  let X := (S).moduli (toUnmarkedClass ρ)
  let Λ := SB.group g n hg X
  let Q := ((S).sourceCusps X).peripheral
  let Γ := FN.markedImage ρ
  obtain ⟨T,hT,hPeriph⟩ := (S).sameSource ρ
  have hC : (Deck Γ).map (MulAut.conj T⁻¹).toMonoidHom = Deck Λ := by
    ext d
    constructor
    · rintro ⟨u,hu,he⟩
      change T⁻¹*u*(T⁻¹)⁻¹ = d at he
      apply (hT d).mpr
      have hEq : T*d*T⁻¹ = u := by rw [← he]; group
      rw [hEq]
      exact hu
    · intro hd
      refine ⟨T*d*T⁻¹,(hT d).mp hd,?_⟩
      change T⁻¹*(T*d*T⁻¹)*(T⁻¹)⁻¹ = d
      group
  let f := (originalMarkedCofiniteDeckEquiv ρ).trans (conjugateDeckEquiv Γ Λ T⁻¹ hC)
  have hRead (d : Deck R) : (f d : PSL2) = T⁻¹*ρ.val.hom d*(T⁻¹)⁻¹ := rfl
  obtain ⟨F,hF,hAct⟩ := ρ.property.marking
  refine ⟨T⁻¹,f,F.trans (Homeomorph.smul (α := ℍ) T⁻¹),
    original_marking_composition_isotopic F _ hF (psl_smul_isotopicToIdentity T⁻¹),hRead,?_,?_,?_⟩
  · intro d z
    change T⁻¹ • F ((d : PSL2) • z) = (f d : PSL2) • (T⁻¹ • F z)
    rw [hAct,hRead]
    simp only [mul_smul,inv_inv,smul_inv_smul]
  · intro d
    rw [hRead,WP.V5.Local.SupportConjugation.isAxial_conjugate_iff]
    exact originalMarkedCofiniteDeckEquiv_axial ρ d
  · intro j
    obtain ⟨d,hd⟩ := hPeriph j
    refine ⟨(f d)⁻¹,?_⟩
    apply Subtype.ext
    change (f ((P).generator j) : PSL2) = ((((f d)⁻¹*(Q.generator j)*((f d)⁻¹)⁻¹ : Deck Λ)) : PSL2)
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,hRead,inv_inv]
    rw [show (Q.generator j : PSL2) = _ from hd]
    group

local notation "L" X => chosenSourceLift (A.model g n X).surface
local instance ambientMarkingDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  source_lift_discrete (A.model g n X).surface (L X)
local instance ambientMarkingFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  source_lift_free (A.model g n X).surface (L X)

/-- Any supplied labelling satisfying original source agreement is exactly
its original ordered parabolic class in the actual native ambient lift. -/
theorem original_sourceCusp_label_eq_peripheralCuspClass
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L X).group)
    (hLabels : SourceLabelsAgree A hc β W₀ hg) (X : G.Moduli g n (fun _ => 0)) (j : Fin n) :
    β X j = peripheralCuspClass (SB.group g n hg X) (L X) ((S).sourceCusps X).peripheral j := by
  let Λ := SB.group g n hg X
  let Q := ((S).sourceCusps X).peripheral
  let m := L X
  let p := cuspClassPrimitive m.group (β X j)
  let q := peripheralPrimitive Λ m Q j
  have hq : m.equivalence q.val = Q.generator j := m.equivalence.apply_symm_apply _
  have hP : β X j = Quotient.mk (parabolicCuspSetoid m.group) p := (Quotient.out_eq _).symm
  obtain ⟨d,hd | hd⟩ := hLabels X j
  · rw [hP]
    symm
    apply (parabolicCuspClass_eq_iff m.group q p).mpr
    refine ⟨m.equivalence.symm d,Or.inl ?_⟩
    apply m.equivalence.injective
    rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply,hq]
    exact Subtype.ext hd
  · rw [hP]
    symm
    apply (parabolicCuspClass_eq_iff m.group q p).mpr
    refine ⟨m.equivalence.symm d,Or.inr ?_⟩
    apply m.equivalence.injective
    rw [map_mul,map_mul,map_inv,map_inv,MulEquiv.apply_symm_apply,hq]
    exact Subtype.ext hd

end WP.V5.GenuineChildCut
