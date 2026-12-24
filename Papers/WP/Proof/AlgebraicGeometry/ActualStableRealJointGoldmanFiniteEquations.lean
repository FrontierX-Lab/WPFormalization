import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentralExtension

/-! A real bar cochain has a primitive if each finite family of equations does. -/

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

theorem extend_finite_equations {A B : Type} [AddCommGroup B] [Module ℝ B]
    (a : A → B) (b : A → ℝ)
    (h : ∀ S : Finset A, ∃ f : B →ₗ[ℝ] ℝ, ∀ j ∈ S, f (a j) = b j) :
    ∃ f : B →ₗ[ℝ] ℝ, ∀ j, f (a j) = b j := by
  classical
  let L := Finsupp.linearCombination ℝ a
  let M := Finsupp.linearCombination ℝ b
  have hk : LinearMap.ker L ≤ LinearMap.ker M := by
    intro c hc
    change L c = 0 at hc
    change M c = 0
    obtain ⟨f,hf⟩ := h c.support
    rw [← map_zero f, ← hc]
    simp only [M,L,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    exact Finset.sum_congr rfl fun j hj => by rw [hf j hj]
  let U := (LinearMap.ker L).liftQ M hk
  let N := U.comp L.quotKerEquivRange.symm.toLinearMap
  obtain ⟨f,hf⟩ := N.exists_extend
  have he (c : A →₀ ℝ) : f (L c) = M c := by
    have h₁ := DFunLike.congr_fun hf (L.quotKerEquivRange (Submodule.Quotient.mk c))
    change f (L c) = U (L.quotKerEquivRange.symm
      (L.quotKerEquivRange (Submodule.Quotient.mk c))) at h₁
    rw [LinearEquiv.symm_apply_apply] at h₁
    exact h₁
  refine ⟨f,fun j => ?_⟩
  simpa only [L,M,Finsupp.linearCombination_single,one_smul] using he (Finsupp.single j 1)

theorem extend_finite_primitive (f : Word → Word → ℝ)
    (h : ∀ S : Finset Word, ∃ z : Word → ℝ, ∀ a ∈ S, ∀ b ∈ S, f a b = diff z a b) :
    ∃ z : Word → ℝ, f = diff z := by
  classical
  let ι (a : Word) := Finsupp.single a (1 : ℝ)
  let A (p : Word × Word) := ι p.2 - ι (p.1*p.2) + ι p.1
  have hf (S : Finset (Word × Word)) : ∃ w : (Word →₀ ℝ) →ₗ[ℝ] ℝ,
      ∀ p ∈ S, w (A p) = f p.1 p.2 := by
    obtain ⟨z,hz⟩ := h (S.image Prod.fst ∪ S.image Prod.snd)
    refine ⟨Finsupp.linearCombination ℝ z, fun p hp => ?_⟩
    have he := hz p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
      p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    simp only [he,diff,A,ι,map_add,map_sub,Finsupp.linearCombination_single,one_smul]
  obtain ⟨w,hw⟩ := extend_finite_equations A (fun p => f p.1 p.2) hf
  refine ⟨fun a => w (ι a), ?_⟩
  funext a b
  simpa only [A,diff,map_add,map_sub] using (hw (a,b)).symm

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
