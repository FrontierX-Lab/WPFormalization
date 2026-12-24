import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableFamily

/-! Compactness of the marked planes on uniformly centred disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology Set

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale Brody

open Sheet WP.Geometry.Prestable
variable {I : Type} {Y : Scheme.{0}} [IsAffine Y] [IsLocallyNoetherian Y] {g n : ℕ}
    (C : StableMarkedCurveFamily Y g n)
    (q : Y ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType q]
    (l : Ultrafilter I) {u : I → Point Y} {v : Point Y}

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "K₀" => closedBall (0 : ℂ) 1
local notation "L" => (l : Filter I)

theorem compact_disk [IsClosedImmersion v] (hr : 2 < 2 * g + n)
    (hv : PointLimit u L v) (D : I → ℂ → Point (T₀))
    (h : ∀ᶠ j in L, ∀ z ∈ K₀, Plot (D j) z ∧
      D j z ≫ (π₀) ≫ q = 𝟙 _ ∧ D j z ≫ (π₀) = u j ∧ Ordinary C (D j z)) :
    ∃ a : ℂ → Point (T₀), ∀ᶠ w in 𝓝 0, Plot a w ∧ a w ≫ (π₀) = v ∧
      Converges (fun t : I × ℂ => D t.1 t.2) (L ×ˢ 𝓝 w) (a w) ∧
      ∀ᶠ t in L ×ˢ 𝓝 w, Plot (D t.1) t.2 ∧ Ordinary C (D t.1 t.2) := by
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
  obtain ⟨a,hp,ha⟩ := A.limit_disk ((π₀) ≫ q) l (F := D) (B := B) (z := 0) hr₁ (by
    filter_upwards [he,h] with i hi hi'
    obtain ⟨j,hj⟩ := hi
    refine ⟨j,fun w hw => ?_⟩
    have ht := hi' w (ball_subset_closedBall (ball_subset_ball hr₂ hw))
    exact ⟨ht.1,ht.2.1,hj w hw⟩)
  obtain ⟨S,hS,s,b,hb,hb'⟩ := hp
  refine ⟨a,?_⟩
  filter_upwards [ha,eventually_eventually_nhds.mpr hb,
    eventually_eventually_nhds.mpr hb',ball_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ)<1)]
      with w hw hw' hw'' hw₀
  refine ⟨⟨S,hS,s,b,hw',hw''⟩,?_,hw,?_⟩
  · have hs : Converges (fun j => D j w) L (a w) :=
      hw.along (tendsto_id.prodMk tendsto_const_nhds)
    have hc' : PointLimit u L (a w ≫ (π₀)) :=
      (hs.post (π₀)).congr (h.mono fun _ hj => (hj w (ball_subset_closedBall hw₀)).2.2.1)
    exact PointLimit.unique hc' hv
  · filter_upwards [h.prod_mk (isOpen_ball.eventually_mem hw₀)] with t ht
    have hi := ht.1 _ (ball_subset_closedBall ht.2)
    exact ⟨hi.1,hi.2.2.2⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
