import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedTurn

/-! Consistently oriented charts for all short pairs across an actual marked neighbourhood. -/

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
local notation "h₁" => stable_succ h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "β" => Deck (Subtype.val (R₁))
local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "I₁" => Fin (WP.dimension g (n + 1))

local notation "h₂" => stable_succ (stable_succ h)
local notation "P₂" => actualWPPeripheral g (n + 2) h₂
local notation "R₂" => actualWPReference g (n + 2) h₂
local notation "β₂" => Deck (Subtype.val (R₂))
local notation "d₂" => WP.dimension g (n + 2)
local notation "S₂" => (Leading.Fixed.mk g (n + 2) h₂ 0 (fun _ => le_rfl))
local notation "X₂" => BorderedWP.MarkedClass (P₂) 0
variable {κ : Type} [Finite κ]

theorem based_window (x : X₂) (p q : κ → Fin (n + 2)) (hp : ∀ i, p i ≠ q i)
    (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    {R : ℝ} (hr : 0 < R) (hr' : R ≤ 1 / 2) (hm : R ≤ bound) :
    ∃ (D : ReferencePants (R₂) (P₂) g) (T : Finset κ) (I : T ↪ Fin d₂),
      Nonempty (ClassicalFNCoordinates D 0) ∧ (∀ i : T, BasedWaist D (I i) (p i) (q i)) ∧
      ∀ᶠ y in 𝓝 x, (∀ i : T, cuff D (I i) y < R ∧ cuff D (I i) y ^ 2 / 2 =
        pairMoment (p i) (q i) (forgetMarking (P₂) 0 y)) ∧ ∀ i, i ∉ T →
        (R / 2) ^ 2 / 2 ≤ pairMoment (p i) (q i) (forgetMarking (P₂) 0 y) := by
  classical
  let _ := Fintype.ofFinite κ
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  change toMarkedClass ρ = x at hρ
  subst x
  let T := Finset.univ.filter fun i => pairMoment (p i) (q i) (toModuli ρ) < R ^ 2 / 2
  have ht (i : κ) : i ∈ T ↔ pairMoment (p i) (q i) (toModuli ρ) < R ^ 2 / 2 := by simp [T]
  choose b hb hL using fun i : T => based_moment h₁ ρ _ _ hr hr' hm ((ht i).mp i.property)
  let a (i : T) := (P₂).generator (p i)
  have ha (i : T) : pslConjugateOrInverse ((P₂).generator (p i)) (a i) :=
    ⟨1,Or.inl (by simp [a])⟩
  obtain ⟨D,I,hI⟩ := short_pants h ρ (fun i : T => p i) (fun i : T => q i)
    (fun i => hp i) (fun i j hij => hd _ _ (Subtype.val_injective.ne hij)) a b ha hb fun i =>
      ⟨(hL i).1,(hL i).2.trans_le hr'⟩
  obtain ⟨F⟩ := Leading.Fixed.exists_chart (S := (S₂)) D
  have hw (i : T) : BasedWaist D (I i) (p i) (q i) := ⟨b i,hb i,hI i⟩
  refine ⟨D,T,I,⟨F⟩,hw,Eventually.and (eventually_all.mpr fun i => ?_)
    (eventually_all.mpr fun i => ?_)⟩
  · have he : cuff D (I i) (toMarkedClass ρ) < R := by
      rw [← coords_cuff F,coords_length,hI]
      exact (hL i).2
    have hx : Continuous (cuff (L := 0) D (I i)) := by
      have hh : cuff D (I i) = fun z => (F.chart z).val.1 (I i) :=
        funext fun z => (chart_length F z (I i)).symm
      rw [hh]
      fun_prop
    filter_upwards [hx.continuousAt.eventually (gt_mem_nhds he)] with y hy
    exact ⟨hy,based_read h₁ F (hw i) y (hy.le.trans hr') (hy.le.trans hm)⟩
  by_cases hi : i ∈ T
  · exact Eventually.of_forall fun _ hn => (hn hi).elim
  have hu : (R / 2) ^ 2 / 2 < R ^ 2 / 2 := by nlinarith [sq_pos_of_pos hr]
  have hv := hu.trans_le (not_lt.mp (mt (ht i).mpr hi))
  have hs := moment_nearby h₁ ρ (p i) (q i) (hp i) hr hr' hm hu.le hv
  apply Filter.mem_of_superset (isOpenMap_toMarkedClass.image_mem_nhds hs)
  rintro _ ⟨σ,hσ,rfl⟩ _
  exact hσ

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
