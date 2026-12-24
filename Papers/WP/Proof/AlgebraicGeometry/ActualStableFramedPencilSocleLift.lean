import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleFrame

/-! Simultaneous lifting of the finite flat pencil and its homogeneous affine basis.
The first cohomology of the original line suffices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {Z : Scheme.{0}} {A : Type} [CommRing A] [IsLocalRing A] {ι κ : Type}
    (O : ι → Z.Opens) (u : ∀ i j, Γ(Z, O i ⊓ O j))

local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "P" => power O u

/-- The chart functions and both lists of primitive basis vectors reduce to
the prescribed data on the original socle quotient. -/
theorem exists_framed_lift [HasExt.{0} (AdditiveSheaves Z)]
    {e : A} (he : e ≠ 0) (hsq : e * e = 0)
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
    {i : Z ⟶ F.prestable.curve} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback i r F.prestable.projection (cut e))
    (hO : iSup O = ⊤) (hu : ∀ j k, IsUnit (u j k)) {m : ℕ} (s t : L m)
    (hs : IsAffineOpen (D s)) (ht : IsAffineOpen (D t)) (hc : D s ⊔ D t = ⊤)
    (hH : Subsingleton (((SheafOfModules.toSheaf Z.ringCatSheaf).obj (P m)).H 1))
    {d : κ → ℕ} {o : κ} (hd : d o = 0) (h₀ : ∀ j, d j = 0 → j = o)
    (B : AffineFrame r (fromSections O u hu s t hs ht hc) d o)
    (ρ : Polynomial ℂ →+* A) :
    let C := fromSections O u hu s t hs ht hc
    ∃ (Q : Coordinates F.prestable.curve) (E : F.prestable.curve ⟶ Line ℂ A ρ)
      (hl : Lifts i C Q) (B' : AffineFrame F.prestable.projection Q d o),
      IsFinite E ∧ Flat E ∧ Realizes ℂ ρ F.prestable.projection Q E ∧
      Realizes ℂ ρ (r ≫ cut e) C (i ≫ E) ∧
      (∀ j, i.appLE Q.U C.U hl.opensU.ge (B'.x j) = B.x j) ∧
      (∀ j, i.appLE Q.V C.V hl.opensV.ge (B'.y j) = B.y j) := by
  let p := F.prestable.projection
  let _ : IsProper p := F.prestable.proper
  let _ : Flat p := F.prestable.flat
  let _ : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  let C := fromSections O u hu s t hs ht hc
  have hD : Difference C.g C.V 1 := difference_of_H1 O u hO hu s t hc hH
  have hL : Solvable C.g C.f :=
    (hD.positive C.reciprocal 2 (by decide)).tangent C.reciprocal
  obtain ⟨Q, hl⟩ := exists_lift he hsq hm h C hL
  obtain ⟨E, hE, hE'⟩ := exists_finite ℂ ρ p Q
  obtain ⟨B', hx, hy⟩ := lift_affine_frame hsq h hl hD hd h₀ B
  refine ⟨Q, E, hl, B', hE, actualStableFinitePencil_flat F E hE'.ground, hE', ?_, hx, hy⟩
  rw [← h.w]
  exact hE'.restrict hl

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
