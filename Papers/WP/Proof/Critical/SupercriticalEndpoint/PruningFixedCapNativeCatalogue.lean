import Papers.WP.Proof.Local.BorderedSource.RootedCoreCoordinates
import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! Q.7's selector on each original fixed-positive WP cap, in a complete
primitive marking of the very same surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Classical ENNReal UpperHalfPlane

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreCover WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.External.ShortFillingGeometry (SimpleTrace curveParam)

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {W : ClassicalWPSource B} {M : HuangBorderedModuliFamily.{u,v,w} G}

/-- For every cap on its own given WP slice, the rooted count at any shore
area and length cutoff equals the count written in its literal marking.
There is one original primitive in the sum for each corresponding class. -/
theorem actual_fixed_positive_cap_rooted_catalogue
    (S : ClassicalBorderedWPSource W M) (k : ℕ) (h : Stable 0 (k+1))
    (L δ mass : ℝ) (hL : 0 < L)
    (X : G.Moduli 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))) (F : ℝ → ℝ≥0∞) :
    let x : Fin 1 → ℝ := fun _ => L
    let Y := M.realize 0 k 1 h x (fun _ => hL) X
    let root := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
    ∃ ρ : BorderedWP.MarkedRepresentation (W.typeData 0 (k+1) h).referencePeripheral
      (carrierBoundaryLengths k x),
    nativeSourcePoint S.slices 0 k 1 h x (fun _ => hL) ρ = X ∧
    ∃ C : CoreCoordinateRealization Y.model.surface (BorderedWP.markedImage ρ),
    (∑ γ ∈ Y.model.curves.short δ,
      if SimpleTrace Y.model γ ∧
        Y.model.curves.trace γ ⊆ WP.External.ShortFillingGeometry.intrinsicInterior Y.model ∧
        (Y.model.surface.area ((Y.model.curves.trace γ)ᶜ \
          connectedComponentIn (Y.model.curves.trace γ)ᶜ root)).toReal = mass
      then F (Y.model.curves.length γ) else 0) =
    ∑ γ ∈ Y.model.curves.short δ,
      let a := C.markedAxisEquiv.symm (Y.model.curves.representative γ)
      let T := range (markedAxisCorePoint a)
      if InjOn (markedAxisCorePoint a) (Ico 0 a.period) ∧
        T ⊆ {p : CorePoint (BorderedWP.markedImage ρ) |
          ∃ z ∈ interior (coreDomain (BorderedWP.markedImage ρ).val.group),
            projection (BorderedWP.markedImage ρ) z = p.val} ∧
        (coreArea (BorderedWP.markedImage ρ)
          (Tᶜ \ connectedComponentIn Tᶜ (C.point.symm root))).toReal = mass
      then F a.period else 0 := by
  let x : Fin 1 → ℝ := fun _ => L
  let e := (S.slices.typeSource 0 (k+1) h).toOriginal (carrierBoundaryLengths k x)
    (carrier_lengths_nonnegative k x (fun _ => hL))
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (e.symm X)
  have hX : nativeSourcePoint S.slices 0 k 1 h x (fun _ => hL) ρ = X :=
    (congrArg e hρ).trans (e.apply_symm_apply X)
  dsimp only
  refine ⟨ρ,hX,?_⟩
  subst X
  let Y := nativeAt S.slices M 0 k 1 h x (fun _ => hL) ρ
  let C := S.native.core 0 k 1 h x (fun _ => hL) ρ
  let root := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
  refine ⟨C,Finset.sum_congr rfl ?_⟩
  intro γ hγ
  let a := C.markedAxisEquiv.symm (Y.model.curves.representative γ)
  have hClass : Y.model.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg Y.model.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (Y.model.curves.class_representative γ)
  have hLength := (C.marked_axis_class_length_trace Y.model.curves a).1
  rw [hClass] at hLength
  have hShort := C.marked_axis_mem_short a δ
  rw [hClass] at hShort
  have hSelect := C.marked_rooted_attachment_iff γ root δ mass
  refine if_congr ?_ (congrArg F hLength) rfl
  constructor
  · intro hNative
    exact (hSelect.mp ⟨hγ,hNative⟩).2
  · intro hMarked
    exact (hSelect.mpr ⟨hShort.mp hγ,hMarked⟩).2

end WP.V5.Stage1.PruningAttachment
