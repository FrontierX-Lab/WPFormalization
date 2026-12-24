import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyRadius

/-! Limits of analytic disks on stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

variable (C : StableMarkedCurveFamily Y g n)
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "σ₀" => C.prestable.marks

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp

variable [IsAffine Y] [IsLocallyNoetherian Y] (q : Y ⟶ k₀) [LocallyOfFiniteType q]
    (A : Panels C.prestable.curve) {u : I → Point Y} {v : Point Y}
    {D : I → ℂ → Point C.prestable.curve}

local notation "p₀" => (π₀) ≫ q
local notation "K₀" => closedBall (0 : ℂ) 1

theorem normal_family [IsClosedImmersion v] (hr : 2 < 2 * g + n)
    (hv : PointLimit u L v) (x : Point (T₀))
    (hx : Converges (fun i => D i 0) L x)
    (h : ∀ᶠ i in L, ∀ z ∈ K₀, Plot (D i) z ∧
      D i z ≫ (p₀) = 𝟙 _ ∧ D i z ≫ (π₀) = u i ∧ Ordinary C (D i z)) :
    ∀ l : Ultrafilter I, ↑l ≤ L →
      Converges (fun t : I × ℂ => D t.1 t.2) ((l : Filter I) ×ˢ 𝓝 0) x := by
  have _ : CompactSpace (T₀) := QuasiCompact.compactSpace_of_compactSpace (π₀)
  obtain ⟨A⟩ := Panels.exists_panels (X := (T₀))
  obtain ⟨B,hB⟩ := A.tube_bounds (π₀) q (point_self v)
  have hB₀ := (tendsto_around.mpr hv).eventually hB
  have hc := (tendsto_around.mpr (show PointLimit (fun _ : Unit => v) (𝓝 ()) v
    from fun _ => tendsto_const_nhds)).eventually hB
  obtain ⟨r,hr₁,hr₂,he⟩ := radius C q A (D := D) hr (B := B) hv
    hc.self_of_nhds (by
      filter_upwards [h,hB₀] with i hi hi' w hw
      have ht := hi w hw
      exact ⟨ht.1,ht.2,hi' ⟨D i w,ht.2.1⟩ ht.2.2.1⟩)
  intro l hl
  obtain ⟨a,_,ha⟩ := A.limit_disk (p₀) l (F := D) (B := B) (z := 0) hr₁ (by
    apply Eventually.filter_mono hl
    filter_upwards [he,h] with i hi hi'
    obtain ⟨j,hj⟩ := hi
    refine ⟨j,fun w hw => ?_⟩
    have ht := hi' w (ball_subset_closedBall (ball_subset_ball hr₂ hw))
    exact ⟨ht.1,ht.2.1,hj w hw⟩)
  have ht := ha.self_of_nhds
  have hs : Converges (fun i => D i 0) l (a 0) :=
    ht.along (tendsto_id.prodMk tendsto_const_nhds)
  have hs' : Converges (fun i => D i 0) l x := hx.along (t := id) (tendsto_id.mono_left hl)
  rwa [← Converges.unique (π₀) hs hs']

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
