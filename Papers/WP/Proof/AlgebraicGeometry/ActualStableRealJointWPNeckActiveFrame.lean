import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairTurn

/-! A common physical turning frame for the short pairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
variable {κ : Type} [Finite κ]

theorem short_frame (hs : 2 < 2 * g + (n - 2)) (x : X₀) (p q : κ → Fin n)
    (hp : ∀ i, p i ≠ q i) (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    (hc : ∀ i, pairMoment (p i) (q i) (forgetMarking (P₀) 0 x) < turnRadius ^ 2 / 2) :
    ∃ (D : ReferencePants (R₀) (P₀) g) (I : κ ↪ I₀),
      Nonempty (ClassicalFNCoordinates D 0) ∧
      ∀ i, BasedWaist D (I i) (p i) (q i) ∧ cuff D (I i) x < turnRadius := by
  classical
  by_cases hk : n < 2
  · have he (i : κ) : False := hp i (Fin.ext (by have := (p i).isLt; have := (q i).isLt; omega))
    exact ⟨actualWPPants g n h,⟨fun i => (he i).elim,fun i _ _ => (he i).elim⟩,
      ⟨actualWPStableFN g n h 0 (fun _ => le_rfl)⟩,fun i => (he i).elim⟩
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n = m + 2 := ⟨n-2,by omega⟩
  subst n
  have h' : 2 < 2 * g + m := by omega
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  change toMarkedClass ρ = x at hρ
  subst x
  choose b hb hL using fun i => based_moment (stable_succ h') ρ _ _ turnRadius_pos
    (min_le_left _ _) (min_le_right _ _) (hc i)
  let P := actualWPPeripheral g (m + 2) h
  let a (i : κ) := P.generator (p i)
  have ha (i : κ) : pslConjugateOrInverse (P.generator (p i)) (a i) :=
    ⟨1,Or.inl (by simp [a])⟩
  obtain ⟨D,I,hI⟩ := short_pants h' ρ p q hp hd a b ha hb fun i =>
    ⟨(hL i).1,(hL i).2.trans_le (min_le_left _ _)⟩
  obtain ⟨F⟩ := Leading.Fixed.exists_chart (S := Leading.Fixed.mk g (m+2) h 0 (fun _ => le_rfl)) D
  refine ⟨D,I,⟨F⟩,fun i => ⟨⟨b i,hb i,hI i⟩,?_⟩⟩
  rw [← coords_cuff F,coords_length,hI]
  exact (hL i).2

theorem active_frame (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q)
    (x : X₀) (hc : pairMoment p q (forgetMarking (P₀) 0 x) < turnRadius ^ 2 / 2) :
    ∃ (D : ReferencePants (R₀) (P₀) g) (i : I₀), Nonempty (ClassicalFNCoordinates D 0) ∧
      BasedWaist D i p q ∧ cuff D i x < turnRadius := by
  obtain ⟨D,I,hF,hI⟩ := short_frame h hs x (fun _ : Unit => p) (fun _ => q)
    (fun _ => hp) (fun i j hij => (hij (Subsingleton.elim i j)).elim) fun _ => hc
  exact ⟨D,I (),hF,hI ()⟩

theorem active_read (hs : 2 < 2 * g + (n - 2))
    {D : ReferencePants (R₀) (P₀) g} (F : ClassicalFNCoordinates D 0)
    {i : I₀} {p q : Fin n} (hi : BasedWaist D i p q) (x : X₀)
    (hl : cuff D i x < turnRadius) :
    pairMoment p q (forgetMarking (P₀) 0 x) = cuff D i x ^ 2 / 2 ∧
    pairMoment p q (forgetMarking (P₀) 0 x) < turnRadius ^ 2 / 2 := by
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    have hh : 2 < 2 * g + n := by omega
    rw [← based_read hh F hi x (hl.le.trans (min_le_left _ _)) (hl.le.trans (min_le_right _ _))]
    have hv : 0 < cuff D i x := ((F.chart x).property i).trans_eq (chart_length F x i)
    exact ⟨rfl,by nlinarith⟩

theorem pairTurn_inactive (hs : 2 < 2 * g + (n - 2)) {p q : Fin n}
    (x : X₀) (hc : turnRadius ^ 2 / 2 ≤ pairMoment p q (forgetMarking (P₀) 0 x)) (t : ℝ) :
    pairTurn h p q t x = x := by
  classical
  have hw : ¬ ∃ y, turnWitness h p q t x y := by
    rintro ⟨_,D,F,i,hi,hl,_⟩
    exact hc.not_gt (active_read h hs F hi x hl).2
  rw [pairTurn,dite_eq_right hw]

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
