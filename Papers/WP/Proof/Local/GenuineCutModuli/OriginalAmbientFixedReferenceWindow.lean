import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowForward

/-! The literal original window of a fixed cut on its original marked
ambient sample retains its actual ordered straightened primitive words. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 560000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "L[" X "]" => chosenSourceLift (A.model g n X).surface
local instance fixedReferenceWindowDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L[X]).group :=
  source_lift_discrete (A.model g n X).surface (L[X])
local instance fixedReferenceWindowFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L[X]).group ℍ :=
  source_lift_free (A.model g n X).surface (L[X])

/-- At a fixed original marked representation, the actual ordered cut
window uses exactly its transported original word in every slot. The
chosen physical axes and their recorded primitive classes are retained. -/
theorem exists_original_ambient_fixed_reference_window
    (X : G.Moduli g n (fun _ => 0))
    (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (f : Deck R ≃* Deck (SB.group g n hg X))
    (F : ℍ ≃ₜ ℍ) (hAct : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
    (hAxes : ∀ d : Deck R, IsAxial (f d : PSL2) ↔ IsAxial (d : PSL2))
    (hPhysical : ∀ d : Deck R, physicalLength (f d : PSL2) = physicalLength (ρ.val.hom d))
    {W : ℝ} (hW : ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ W) :
    ∃ (b : Fin r → PSLAxis (SB.group g n hg X)) (_hb : IsSimpleCut (SB.group g n hg X) b)
      (ω : Window (A.model g n X) r W),
      (∀ i, (b i).deck = f (a i).deck) ∧
      nativeTuple (A.model g n X) (hc g n X) (L[X]) ω =
        prescribedNativeTuple (SB.group g n hg X) (L[X]) b ∧
      ∀ i, (A.model g n X).curves.length (ω.val i) = physicalLength (ρ.val.hom (a i).deck) := by
  let B := A.model g n X
  let Λ := SB.group g n hg X
  have hAx (i : Fin r) : IsAxial (f (a i).deck : PSL2) :=
    (hAxes (a i).deck).mpr ⟨(a i).axis,(a i).isometry,(a i).period,(a i).period_pos,(a i).translates⟩
  obtain ⟨b,hWords,hb⟩ := exists_geometrically_transported_simple_axes R Λ a ha f F hAct hAx
  have hLength (i : Fin r) : (b i).period = physicalLength (ρ.val.hom (a i).deck) := by
    have hp := psl_period_eq_translationLength ((b i).deck : PSL2) (b i).axis (b i).isometry (b i).period
      (b i).period_pos (b i).translates
    refine hp.trans ?_
    exact (congrArg (fun d : Deck Λ => physicalLength (d : PSL2)) (hWords i)).trans (hPhysical (a i).deck)
  obtain ⟨ω,hω,_⟩ := original_ambient_window_existsUnique_from_axes B (hc g n X)
    (SB.regularity g n hg X) (L[X]) b hb (fun i => (hLength i).trans_le (hW i))
  refine ⟨b,hb,ω,hWords,hω,fun i => ?_⟩
  have hLen := primitiveEquiv_length B.surface (hc g n X) B.curves (L[X]) (ω.val i)
  have hTu : (primitiveEquiv B.surface (hc g n X) B.curves (L[X])) (ω.val i) =
      prescribedNativeTuple Λ (L[X]) b i := congrFun hω i
  rw [hTu] at hLen
  exact hLen.symm.trans ((prescribedNativeTuple_length Λ (L[X]) b i).trans (hLength i))

end WP.V5.GenuineChildCut
