import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSurfaceFunctional
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanComparison

/-! A common conjugator on every line along which two marked germs agree. -/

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

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem line_gauge (F₀ : ClassicalFNCoordinates D L) (a : Fin (WP.dimension g n))
    (hu : Regular u x) (hs : Regular u' x) :
    ∃ f : V → PSL2, Liftable f x ∧
      ∀ v : V, (∀ᶠ t : ℝ in 𝓝 0, toMarkedClass (u (x + t • v)) =
        toMarkedClass (u' (x + t • v))) →
      ∀ᶠ t : ℝ in 𝓝 0, ∀ b, (u' (x + t • v)).val.hom b =
        f (x + t • v) * (u (x + t • v)).val.hom b * (f (x + t • v))⁻¹ := by
  obtain ⟨Q⟩ := pair_nonempty F₀ a
  obtain ⟨p,hp,hp'⟩ := local_gauge Q hu
  obtain ⟨q,hq,hq'⟩ := local_gauge Q hs
  refine ⟨_, hq.inv.mul hp, ?_⟩
  intro v hc
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun t : ℝ => x + t • v) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually hp',ht.eventually hq',hc] with t' ha hb he b
  have h := ha b
  rw [he,hb b] at h
  let z := x + t' • v
  change _ = (q z)⁻¹ * p z * _ * ((q z)⁻¹ * p z)⁻¹
  calc
    _ = (q z)⁻¹ * (q z * (u' z).val.hom b * (q z)⁻¹) * q z := by dsimp only [z]; group
    _ = _ := by rw [h]; dsimp only [z]; group

theorem line_velocity (hu : Regular u x) (hs : Regular u' x)
    {f : V → PSL2} (hf : Liftable f x) (v : V)
    (he : ∀ᶠ t : ℝ in 𝓝 0, ∀ b, (u' (x + t • v)).val.hom b =
        f (x + t • v) * (u (x + t • v)).val.hom b * (f (x + t • v))⁻¹) :
    ∃ X, velocity hs v = (act (f x) ∘ velocity hu v) + cob (u' x) X := by
  let γ := fun t : ℝ => x + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hγ : γ 0 = x := by simp [γ]
  obtain ⟨X,hX⟩ := direction hf v
  obtain ⟨Y,hY⟩ := direction hf.inv v
  refine ⟨X, ?_⟩
  funext b
  have h := (hX γ hγ hd).conjugation (hY γ hγ hd) (velocity_along hu γ hγ hd b)
  have h₀ := he.self_of_nhds b
  rw [zero_smul,add_zero] at h₀
  have hh := (velocity_along hs γ hγ hd b).unique
    (h.congr (he.mono fun _ ht => (ht b).symm))
  simp only [Function.comp_apply, hγ, ← h₀] at hh
  rw [hh, Pi.add_apply, Function.comp_apply, cob, ← add_sub_assoc, add_comm X]


end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
