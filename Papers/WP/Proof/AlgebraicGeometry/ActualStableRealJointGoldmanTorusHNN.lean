import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedCuffStableLetters
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTorusLetter

/-! Transfer the actual HNN presentation and recover the free torus basis. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open scoped Pointwise UpperHalfPlane
open Leading.Fixed Leading.Fixed.Full

variable {a : PSLAxis G.val} (S : CutSides a)
local notation "U" => componentRegion a S.left
local notation "W" => componentRegion a S.right
local notation "H" => componentStabilizer a S.left

open WP.V5.BoundaryRelabelProposal
open FreeGroup (of)

theorem change_letter (N T : NonseparatingSides S)
    (hT : NonseparatingPresentation.{0} T) : NonseparatingPresentation.{0} N := by
  intro K _ f k he
  let c : H := ⟨N.stableLetter⁻¹ * T.stableLetter,
    physical_nonseparating_stable_letters_same_coset N T⟩
  have hc : T.stableLetter = N.stableLetter * c.val := (mul_inv_cancel_left _ _).symm
  have hh (e : wallStabilizer a) :
      (k * f c)⁻¹ * f (edgeToLeft S e) * (k * f c) = f (edgeConjugateLeft T e) := by
    have hr : edgeConjugateLeft T e = c⁻¹ * edgeConjugateLeft N e * c := by
      apply Subtype.ext
      change T.stableLetter⁻¹ * e.val * T.stableLetter =
        c.val⁻¹ * (N.stableLetter⁻¹ * e.val * N.stableLetter) * c.val
      rw [hc]
      group
    rw [hr, map_mul, map_mul, map_inv, ← he]
    group
  obtain ⟨g, ⟨hg, hd⟩, hu⟩ := hT K f (k * f c) hh
  refine ⟨g, ⟨?_, hd⟩, ?_⟩
  · rw [hc, map_mul, hd] at hg
    exact mul_right_cancel hg
  rintro p ⟨hp, hq⟩
  exact hu p ⟨by rw [hc, map_mul, hp, hq], hq⟩

theorem hnn_free (N : NonseparatingSides S) (hN : NonseparatingPresentation.{0} N)
    (h : freePair (edgeToLeft S (seamWord S)) (edgeConjugateLeft N (seamWord S))) :
    freePair a.deck N.stableLetter := by
  intro K _ x y
  obtain ⟨f, ⟨ha, hb⟩, hu⟩ := h K x (y⁻¹ * x * y)
  let p := (MulAut.conj y⁻¹).toMonoidHom.comp (f.comp (edgeToLeft S))
  let q := f.comp (edgeConjugateLeft N)
  have hp (e : wallStabilizer a) : p e = y⁻¹ * f (edgeToLeft S e) * y := by
    change y⁻¹ * f (edgeToLeft S e) * (y⁻¹)⁻¹ = _
    rw [inv_inv]
  have he (e : wallStabilizer a) : y⁻¹ * f (edgeToLeft S e) * y = f (edgeConjugateLeft N e) := by
    rw [← hp]
    exact edge_ext S p q (by rw [hp, ha]; exact hb.symm) e
  obtain ⟨g, ⟨hg, hd⟩, ug⟩ := hN K f y he
  refine ⟨g, ⟨(hd (edgeToLeft S (seamWord S))).trans ha, hg⟩, ?_⟩
  rintro r ⟨hr, ht⟩
  apply ug r
  refine ⟨ht, DFunLike.congr_fun (hu (r.comp (H).subtype) ⟨hr, ?_⟩)⟩
  change r (N.stableLetter⁻¹ * a.deck * N.stableLetter) = y⁻¹ * x * y
  rw [map_mul, map_mul, map_inv, hr, ht]

theorem deck_of_pair {u v : Word} (h : freePair u v) : Nonempty (FreeGroup Bool ≃* Word) := by
  let f : FreeGroup Bool →* Word := FreeGroup.lift fun i => if i then v else u
  have h₀ : f (of false) = u := by simp [f]
  have h₁ : f (of true) = v := by simp [f]
  obtain ⟨k, hx, hy⟩ := (h (FreeGroup Bool) (of false) (of true)).exists
  have hl : k.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (_ | _)
    · exact (congrArg k h₀).trans hx
    exact (congrArg k h₁).trans hy
  have hr : f.comp k = MonoidHom.id _ := (h _ u v).unique
    ⟨(congrArg f hx).trans h₀, (congrArg f hy).trans h₁⟩ ⟨rfl, rfl⟩
  exact ⟨MulEquiv.ofBijective f ⟨(show Function.LeftInverse k f from
    fun x => DFunLike.congr_fun hl x).injective, (show Function.RightInverse k f from
    fun x => DFunLike.congr_fun hr x).surjective⟩⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
