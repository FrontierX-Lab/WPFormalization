import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeLimit

/-! A family of nodes converging to one fixed node eventually has vanishing smoothing parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open SmoothingDensity Filter
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ
variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat finite_bad

variable {Z : Scheme.{0}} {j : Z ⟶ F.prestable.curve} [Etale j]
  (C : ActualRelativeStandardNodeChart F.prestable.projection j)

attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

variable [IsLocallyNoetherian S] [IsAffine S]

theorem detects {I : Type} {l : Ultrafilter I} {u : I → Point (bad F)}
    {v : I → Point (Spec (CommRingCat.of C.coeff))} {a : Point (bad F)} {m : k ⟶ Z}
    (hu : PointLimit u l a) (hv : PointLimit v l (special C m)) (hm : m ≫ j = a ≫ inc F)
    (h : ∀ᶠ i in (l : Filter I), u i ≫ projection F = v i ≫ C.v) :
    ∀ᶠ i in (l : Filter I), pull (v i) C.smoothing = 0 := by
  let _ : IsAffine (bad F) := isAffine_of_isAffineHom (projection F)
  let r := C.n ≫ relativeAffineNodeProjection C.smoothing
  let e := pullback.lift j r C.projection_eq
  let _ : Etale (e ≫ pullback.fst p C.v) := by rw [pullback.lift_fst]; infer_instance
  let _ : Etale e := Etale.of_comp e (pullback.fst p C.v)
  have ha : a ≫ projection F = special C m ≫ C.v := by
    change a ≫ inc F ≫ p = (m ≫ r) ≫ C.v
    rw [← Category.assoc,← hm,Category.assoc,C.projection_eq,Category.assoc]
    unfold r
    rw [Category.assoc]
  obtain ⟨w,hw,hw'⟩ := pair_converges hu hv ha h
  let z := pullback.lift a (special C m) ha
  let b := pullback.fst (projection F) C.v
  let c := pullback.snd (projection F) C.v
  let g₀ : pullback (projection F) C.v ⟶ pullback p C.v :=
    pullback.lift (b ≫ inc F) c ((Category.assoc _ _ _).trans pullback.condition)
  have hz : z ≫ g₀ = m ≫ e := by
    apply pullback.hom_ext
    · simp only [g₀,z,b,e,Category.assoc,pullback.lift_fst,hm]
      rw [← Category.assoc,pullback.lift_fst]
    · simp only [g₀,z,c,e,Category.assoc,pullback.lift_snd]
      rfl
  have ho : z o ∈ g₀ ⁻¹' Set.range e := by
    exact ⟨m o,congrArg (fun y : k ⟶ pullback p C.v => y o) hz.symm⟩
  filter_upwards [hw',open_near hw (e.isOpenMap.isOpen_range.preimage g₀.continuous) ho]
    with i hi he
  obtain ⟨y,hy⟩ := he
  obtain ⟨a',ha',_⟩ := actualEtale_lift_algebraicallyClosedPoint e (w i ≫ g₀) y hy
  have hx : a' ≫ j = u i ≫ inc F := by
    have eq := congrArg (· ≫ pullback.fst p C.v) ha'
    simp only [e,g₀,b,Category.assoc,pullback.lift_fst] at eq
    rwa [← Category.assoc,hi.1] at eq
  have hy' : special C a' = v i := by
    have eq := congrArg (· ≫ pullback.snd p C.v) ha'
    simp only [e,g₀,c,Category.assoc,pullback.lift_snd,hi.2] at eq
    exact eq
  rw [← hy']
  apply chart_zero F C
  rw [← Scheme.Hom.comp_apply,hx]
  have h' : (u i ≫ inc F) o ∈ Set.range (inc F) := ⟨_,rfl⟩
  rw [inc_range] at h'
  exact h'


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
