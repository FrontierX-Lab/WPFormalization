import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRealization
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes

/-! A literal ordered-cut marking reversal exposes the original oriented
plane marking and the deck words of its canonical native cut axes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

universe u v w
variable {P₀ : PsiTheory} {G₀ : WeilPeterssonGeometry.{u,v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u,v,w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}
  {g n r : ℕ} {hg : WP.Stable g n} (S : ClassicalWPTypeSource B g n hg)
  (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (b : Fin r → PSLAxis S.reference.val)
local notation "Γ" => S.reference.val
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup
local notation "κ" => prescribedNativeTuple Γ l b
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ

omit [DiscreteTopology l.group] in
/-- The original stabilizer realization provides the genuine ambient
oriented marking, preserving the chosen original cusp words, and the
literal reversed primitive conjugacies in the canonical native axes. -/
theorem original_reference_flip_marking_data
    (ε : Fin r → Bool) (hFlip : ReferenceOrderedCutFlip M b ε) :
    ∃ f : MulAut (Deck Γ), GeometricMarkingChange P f ∧
      ∃ δ : Fin r → Deck Γ, ∀ i, f ((a) i).deck =
        δ i * (if ε i then ((a) i).deck⁻¹ else ((a) i).deck) * (δ i)⁻¹ := by
  let : (M).inner.Normal := (M).inner_normal
  obtain ⟨j,hj⟩ := hFlip
  obtain ⟨q,hq⟩ := QuotientGroup.mk_surjective j.val
  have he : mappingClassOf P M q = j.val := hq
  let f := q.val
  have hGeo : GeometricMarkingChange P f := ((M).geometric_mem f).mp q.property
  have hWords (i : Fin r) : ∃ d : Deck Γ, f (b i).deck =
      d * (if ε i then (b i).deck⁻¹ else (b i).deck) * d⁻¹ := by
    have h := hj i
    rw [← he,markingClassOf_conjClass] at h
    obtain ⟨d,hd⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
    exact ⟨d,hd.symm⟩
  have hCan (i : Fin r) : ∃ d : Deck Γ, f ((a) i).deck =
      d * (if ε i then ((a) i).deck⁻¹ else ((a) i).deck) * d⁻¹ := by
    let p := nativePrimitiveAxis Γ l (b i)
    let q := Classes.representative l.group (κ i)
    let E := (deckEquiv l.group).symm.trans l.equivalence
    have hClass : Classes.classOf l.group q = Classes.classOf l.group p :=
      Classes.class_representative l.group (κ i)
    have hRep : ∃ d : Deck Γ, (b i).deck = d * ((a) i).deck * d⁻¹ ∨
        (b i).deck = d * ((a) i).deck⁻¹ * d⁻¹ := by
      have hp : E p.deck = (b i).deck := by
        change l.equivalence ((deckEquiv l.group).symm ((deckEquiv l.group) (l.equivalence.symm (b i).deck))) = _
        rw [(deckEquiv l.group).symm_apply_apply,l.equivalence.apply_symm_apply]
      have hq : E q.deck = ((a) i).deck := rfl
      obtain ⟨d,hd | hd⟩ := (Classes.class_eq_iff l.group _ _).mp hClass
      · exact ⟨E d,Or.inl (by simpa only [map_mul,map_inv,hp,hq] using congrArg E hd)⟩
      · exact ⟨E d,Or.inr (by simpa only [map_mul,map_inv,hp,hq] using congrArg E hd)⟩
    exact conjugacy_reversal_independent_of_representative f ((a) i).deck (b i).deck (ε i) hRep (hWords i)
  exact ⟨f,hGeo,fun i => (hCan i).choose,fun i => (hCan i).choose_spec⟩

end WP.V5.GenuineChildCut
