import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarBorelWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceFibre

/-! The complete ordered window fibre, without a length cutoff or an isotropy exclusion. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.BasedCarrier WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)
local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "L" X => chosenSourceLift (A.model g n X).surface
local instance fullWinDisc (X : G.Moduli g n (fun _ => 0)) :
  DiscreteTopology (L X).group :=
  source_lift_discrete (A.model g n X).surface (L X)
local instance fullAmbientFibreFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  source_lift_free (A.model g n X).surface (L X)

local notation "B" X => A.model g n (X)
local notation "Λ" X => SB.group g n hg (X)
local notation "m" X => L (X)

local notation "D₀[" l "," a "," ha "]" =>
  cutData (l).group (prescribedNativeTuple R l a)
    (prescribedNativeTuple_simple_disjoint R l a ha).1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.2
    (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)

set_option maxHeartbeats 1900000 in
-- Each tuple may need its own bound. The based deck marking stays fixed for the whole fibre.
theorem full_ambient_reference_fibre
    (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n
      hg).referencePeripheral)
    (hX : (S).moduli (toUnmarkedClass ρ) = X)
    (D : MulticurveCutData n r) (I : (D₀[l,a,ha]).Isomorphism D)
    (Ω : Set (Fin r → H.Primitive g n X))
    (hIn : ∀ κ : Ω, ∃ (W : ℝ) (ω : Window (B X) r W),
      (A.primitiveEquiv g n X).symm ∘ ω.val = κ.val ∧
      Nonempty ((descriptor (B X) (hc g n X) (m X) (β X) ω).Isomorphism D))
    (hOut : ∀ {W} (ω : Window (B X) r W),
      Nonempty ((descriptor (B X) (hc g n X) (m X) (β X) ω).Isomorphism D) →
      (A.primitiveEquiv g n X).symm ∘ ω.val ∈ Ω) :
    let Orbit := MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (a i).deck)
    ∃ (T : PSL2) (f : Deck R ≃* Deck (Λ X)) (F : ℍ ≃ₜ ℍ) (E : Ω ≃ Orbit),
      IsotopicToIdentity F ∧
      (∀ d : Deck R, (f d : PSL2) = T * ρ.val.hom d * T⁻¹) ∧
      (∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z) ∧
      (∀ j, ∃ d : Deck (Λ X),
        f ((P).generator j) = d * ((S).sourceCusps X).peripheral.generator j * d⁻¹) ∧
      ∀ κ : Ω, ∃ (W : ℝ) (ω : Window (B X) r W),
        (A.primitiveEquiv g n X).symm ∘ ω.val = κ.val ∧
        Nonempty ((descriptor (B X) (hc g n X) (m X) (β X) ω).Isomorphism D) ∧
        (E κ).val = originalAmbientWindowReferenceWords (B X) (hc g n X)
          (SB.regularity g n hg X) (m X) f ω ∧
        ∀ i, originalMarkedWordLength ρ ((E κ).val i) = (B X).curves.length (ω.val i) := by
  classical
  subst X
  intro Orbit
  let X := (S).moduli (toUnmarkedClass ρ)
  obtain ⟨T,f,F,hF,hRead,hAct,hAx,hPeripheral⟩ := exists_original_ambient_deck_marking A hc W₀ hg ρ
  have hPhysical (d : Deck R) : physicalLength (f d : PSL2) = physicalLength (ρ.val.hom d) := by
    rw [hRead,physicalLength_conjugate]
  choose width ω hω hShape using hIn
  let word := fun κ : Ω => originalAmbientWindowReferenceWords (B X) (hc g n X)
    (SB.regularity g n hg X) (m X) f (ω κ)
  have hReadout (κ : Ω) : word κ ∈ Orbit ∧
      ∀ i, originalMarkedWordLength ρ (word κ i) = (B X).curves.length ((ω κ).val i) := by
    obtain ⟨c,hc₀,hWords,hLen,⟨hIso⟩⟩ :=
      original_ambient_window_pullback_in_fixed_marking A hc W₀ hg X β hLabels ρ l
        f F hF hPhysical hAct hAx hPeripheral (ω κ)
    obtain ⟨J⟩ := hShape κ
    obtain ⟨k,hOrbit⟩ :=
      original_reference_tuples_same_orbit_of_native_cut_isomorphism W₀ S l a c ha hc₀
        (hIso.trans (J.trans I.symm)).symm
    exact ⟨⟨k,funext fun i => (hOrbit i).trans (hWords i).symm⟩,hLen⟩
  let p (κ : Ω) : Orbit := ⟨word κ,(hReadout κ).1⟩
  have hsame (κ : Ω) {w : ℝ} (v : Window (B X) r w)
      (hv : (A.primitiveEquiv g n X).symm ∘ v.val = κ.val) : v.val = (ω κ).val := by
    funext i
    exact (A.primitiveEquiv g n X).symm.injective (congrFun (hv.trans (hω κ).symm) i)
  have hInject : Injective p := by
    intro j k h
    let w := max (width j) (width k)
    let lift (i : Ω) (hh : width i ≤ w) : Window (B X) r w :=
      ⟨(ω i).val,(ω i).property.1,(ω i).property.2.1,(ω i).property.2.2.1,
        fun b => ((ω i).property.2.2.2 b).trans hh⟩
    have hh : lift j (le_max_left _ _) = lift k (le_max_right _ _) :=
      originalAmbientWindowReferenceWords_injective (B X) (hc g n X)
        (SB.regularity g n hg X) (m X) f (congrArg Subtype.val h)
    apply Subtype.ext
    exact (hω j).symm.trans ((congrArg (fun v : Window (B X) r w =>
      (A.primitiveEquiv g n X).symm ∘ v.val) hh).trans (hω k))
  have hOnto : Surjective p := by
    intro u
    let w := ∑ i, |originalMarkedWordLength ρ (u.val i)|
    have hb (i) : originalMarkedWordLength ρ (u.val i) ≤ w :=
      (le_abs_self _).trans (Finset.single_le_sum
        (f := fun j => |originalMarkedWordLength ρ (u.val j)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    obtain ⟨v,hv,⟨hV⟩⟩ := exists_original_ambient_window_of_reference_orbit A hc W₀ hg X β
      hLabels ρ l a ha f F hF hPhysical hAct hAx hPeripheral u hb
    let κ : Ω := ⟨_,hOut v ⟨hV.trans I⟩⟩
    have he := hsame κ v rfl
    let v' : Window (B X) r w := ⟨(ω κ).val,he ▸ v.property⟩
    have h' : v' = v := Subtype.ext he.symm
    rw [← h'] at hv
    exact ⟨κ,Subtype.ext hv⟩
  exact ⟨T,f,F,Equiv.ofBijective p ⟨hInject,hOnto⟩,hF,hRead,hAct,hPeripheral,
    fun κ => ⟨width κ,ω κ,hω κ,hShape κ,rfl,(hReadout κ).2⟩⟩

end WP.V5.GenuineChildCut
