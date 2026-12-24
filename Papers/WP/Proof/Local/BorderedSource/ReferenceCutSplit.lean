import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkedOrbit
import Papers.WP.Proof.Local.BorderedSource.RelativeCutCusps

/-! A source cuff split is read upstairs in the same reference marking.
The original cusp label is transported by its actual peripheral word. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set
open scoped UpperHalfPlane Pointwise

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.Local.FN
open WP.V5.Spectral (carrierBoundaryLengths)

/-- The actual complementary region of the simple pulled-back curve in
the reference plane, with the original lift of the root transported. -/
def referenceLoopRegion {R : SurfaceGroup}
    (f : ℍ ≃ₜ ℍ) (u : ℝ → ℍ) (y : ℍ) : Set ℍ :=
  connectedComponentIn
    (projection R ⁻¹' (projection R '' range (f.symm ∘ u)))ᶜ (f.symm y)

/-- The exact reference-side cusp criterion. A label lies on a chosen
physical shore iff a reference conjugate of its original peripheral
word preserves the corresponding actual component of the reference loop. -/
theorem reference_cut_split_of_marking
    {R : CofiniteSurfaceGroup} {k b : ℕ} {P : PeripheralSystem R.val (k+b)}
    {x : Fin b → ℝ} (hx : ∀ i, 0 < x i)
    (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k x))
    (a : PSLAxis (BorderedWP.markedImage ρ))
    (hs : InjOn (fun t => projection (BorderedWP.markedImage ρ) (a.axis t)) (Ico 0 a.period))
    (y : ℍ) (hy : y ∈ cutOpen (BorderedWP.markedImage ρ) (fun _ : Fin 1 => a)) :
    let Γ := BorderedWP.markedImage ρ
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    let v : Vertex Γ cut := ConnectedComponents.mk ⟨y,hy⟩
    let P₀ := markedCuspPeripherals hx ρ
    ∃ f : ℍ ≃ₜ ℍ,
      (∀ d : Deck R.val, ∀ z : ℍ, f (d • z) = markedReferenceDeckEquiv ρ d • f z) ∧
      f '' referenceLoopRegion (R:=R.val) f a.axis y = componentRegion Γ cut v ∧
      ∀ j : Fin k, downstairsComponent Γ cut (cuspVertex Γ cut P₀ j) =
          downstairsComponent Γ cut v ↔
        ∃ d : Deck R.val,
          (fun z : ℍ => (d * P.generator (Fin.castAdd b j) * d⁻¹ : Deck R.val) • z) ''
            referenceLoopRegion (R:=R.val) f a.axis y = referenceLoopRegion (R:=R.val) f a.axis y := by
  dsimp only
  let Γ := BorderedWP.markedImage ρ
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let v : Vertex Γ cut := ConnectedComponents.mk ⟨y,hy⟩
  let P₀ := markedCuspPeripherals hx ρ
  let e := markedReferenceDeckEquiv ρ
  obtain ⟨f,_,hf⟩ := ρ.property.marking
  have hmark (d : Deck R.val) (z : ℍ) : f (d • z) = e d • f z := hf d z
  let E := markedOrbitHomeomorph e f hmark
  let T := projection R.val '' range (f.symm ∘ a.axis)
  have hProj (z : ℍ) : E (projection R.val z) = projection Γ (f z) := rfl
  have hTrace : E '' T = downstairsCut Γ cut := by
    rw [show T = projection R.val '' range (f.symm ∘ a.axis) from rfl,image_image]
    ext q
    simp only [downstairsCut,cut,pslAxisTrace,iUnion_const,mem_image,mem_range,Function.comp_apply]
    constructor
    · rintro ⟨_,⟨t,rfl⟩,ht⟩
      rw [hProj,f.apply_symm_apply] at ht
      exact ⟨a.axis t,⟨t,rfl⟩,ht⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨f.symm (a.axis t),⟨t,rfl⟩,by rw [hProj,f.apply_symm_apply]⟩
  let U := (projection R.val ⁻¹' T)ᶜ
  have hU : f '' U = cutOpen Γ cut := by
    apply subset_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change projection Γ (f z) ∉ downstairsCut Γ cut
      rw [←hProj,←hTrace,E.injective.mem_set_image]
      exact hz
    · intro z hz
      refine ⟨f.symm z,?_,f.apply_symm_apply z⟩
      change projection R.val (f.symm z) ∉ T
      rw [←E.injective.mem_set_image,hTrace,hProj,f.apply_symm_apply]
      exact hz
  have hyU : f.symm y ∈ U := by
    rw [←f.injective.mem_set_image,hU,f.apply_symm_apply]
    exact hy
  let V := referenceLoopRegion (R:=R.val) f a.axis y
  have hV : f '' V = componentRegion Γ cut v := by
    have h := f.image_connectedComponentIn hyU
    rw [hU,f.apply_symm_apply,←componentRegion_eq_componentIn Γ cut v ⟨y,hy⟩ rfl] at h
    exact h
  have hSimple : IsSimpleCut Γ cut :=
    ⟨fun _ => hs,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  refine ⟨f,hmark,hV,?_⟩
  intro j
  have hPeripheral : P₀.generator j = e (P.generator (Fin.castAdd b j)) := rfl
  rw [label_assigned_iff Γ cut P₀ hSimple v j]
  have hImage (g : Deck R.val) :
      f '' ((fun z : ℍ => g • z) '' V) =
        (fun z : ℍ => (e g : PSL2) • z) '' componentRegion Γ cut v := by
    rw [←hV,image_image,image_image]
    exact congrArg (fun g : ℍ → ℍ => g '' V) (funext (hmark g))
  have hConjugate (d : Deck R.val) :
      e (d * P.generator (Fin.castAdd b j) * d⁻¹) = e d * P₀.generator j * (e d)⁻¹ := by
    rw [hPeripheral,map_mul,map_mul,map_inv]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨d,rfl⟩ := e.surjective d
    refine ⟨d, Set.image_injective.mpr f.injective ?_⟩
    rw [hImage,hV,hConjugate]
    exact (mem_componentStabilizer_iff_region Γ cut v _).mp hd
  · rintro ⟨d,hd⟩
    refine ⟨e d,(mem_componentStabilizer_iff_region Γ cut v _).mpr ?_⟩
    rw [←hConjugate,←hImage (d * P.generator (Fin.castAdd b j) * d⁻¹),hd,hV]

end WP.V5.Local.BorderedSource
