import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyBound

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {W X Y : Scheme.{0}}
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {U : Set ℂ}

namespace Panels

variable (A : Panels X) (p : X ⟶ k₀) [LocallyOfFiniteType p]
variable {F : I → ℂ → Point X} {B : ℝ}

theorem analytic_of_projection {a : ℂ → Point X} (i : A.Index)
    (b : ℂ → Point (A.dom i)) {z : ℂ} (ha : Plot a z)
    (he : ∀ᶠ w in 𝓝 z, b w ≫ A.incl i = a w) : AnalyticPoints b z := by
  obtain ⟨c,hc,hc'⟩ := ha.lift _ he.self_of_nhds
  have h : b =ᶠ[𝓝 z] c :=
    (he.and hc').mono fun _ hw => (cancel_mono (A.incl i)).mp (hw.1.trans hw.2.symm)
  unfold AnalyticPoints RegularNear at *
  filter_upwards [hc,eventually_eventually_nhds.mpr h] with w hw hw' r
  exact (hw r).congr (hw'.mono fun _ hy => by dsimp; rw [hy])

theorem extract (l : Ultrafilter I) (j : A.Index) (ho : IsOpen U) (hu : U.Nonempty)
    (h : ∀ᶠ i in (l : Filter I), ∀ z ∈ U,
      Plot (F i) z ∧ F i z ≫ p = 𝟙 _ ∧ F i z ∈ A.region p j B) :
    ∃ (a : ℂ → Point (A.dom j)) (b : I → ℂ → Point (A.dom j)),
      (∀ᶠ i in (l : Filter I), ∀ z ∈ U, b i z ≫ A.incl j = F i z) ∧
      ∀ z ∈ U, AnalyticPoints a z ∧
        PointLimit (fun t : I × ℂ => b t.1 t.2) ((l : Filter I) ×ˢ 𝓝 z) (a z) := by
  classical
  obtain ⟨z,hz⟩ := hu
  obtain ⟨i,hi⟩ := h.exists
  let _ : Nonempty (Point (A.dom j)) := ⟨(hi z hz).2.2.choose⟩
  let b := fun i w => Classical.epsilon fun t : Point (A.dom j) =>
    t ≫ A.incl j = F i w ∧ bounded (A.incl j ≫ p) B t
  have hb : ∀ᶠ i in (l : Filter I), ∀ w ∈ U, b i w ≫ A.incl j = F i w ∧
      bounded (A.incl j ≫ p) B (b i w) :=
    h.mono fun _ ht w hw => Classical.epsilon_spec (ht w hw).2.2
  have ha : ∀ᶠ i in (l : Filter I), ∀ w ∈ U,
      AnalyticPoints (b i) w ∧ b i w ≫ A.incl j ≫ p = 𝟙 _ ∧
        bounded (A.incl j ≫ p) B (b i w) := by
    filter_upwards [h,hb] with k hk hk' w hw
    refine ⟨A.analytic_of_projection j (b k) (hk w hw).1 ?_,?_,(hk' w hw).2⟩
    · exact (ho.eventually_mem hw).mono fun _ ht => (hk' _ ht).1
    rw [← Category.assoc,(hk' w hw).1]
    exact (hk w hw).2.1
  obtain ⟨a,ha'⟩ := affine_normal _ l ho ha
  exact ⟨a,b,hb.mono fun _ ht _ hw => (ht _ hw).1,ha'⟩

end Panels

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
