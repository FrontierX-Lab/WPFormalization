import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodySelect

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

variable (A : Panels X) (f : X ⟶ Y) [IsAffine Y] [IsProper f]
    (q : Y ⟶ k₀) [LocallyOfFiniteType q]
local notation "p" => f ≫ q

variable {l : Ultrafilter I} {P : I → Point X → Prop} {B : ℝ}
    {u : I → Point Y} {v : Point Y} {N : I → ℝ}

theorem entire {F : I → ℂ → Point X} (hv : PointLimit u l v)
    (hc : ∀ t : Rational (p), t.val ≫ f = v → ∃ j, t.val ∈ A.region (p) j B)
    (h : ∀ᶠ i in (l : Filter I), ∀ j, ¬ ∀ w ∈ ball (0 : ℂ) 1, F i w ∈ A.region (p) j B)
    (hs : ∀ z : ℂ, ∀ᶠ i in (l : Filter I), ∃ j, ∀ w ∈ ball z (1 / 2 : ℝ),
      Plot (F i) w ∧ (F i w ≫ (p) = 𝟙 _ ∧ F i w ≫ f = u i ∧ P i (F i w)) ∧
        F i w ∈ A.region (p) j B) :
    ∃ g : ℂ → Point X, (∃ z, g z ≠ g 0) ∧ ∀ z, Plot g z ∧ g z ≫ f = v ∧
      Converges (fun t : I × ℂ => F t.1 t.2) ((l : Filter I) ×ˢ 𝓝 z) (g z) ∧
      ∀ᶠ i in (l : Filter I), ∀ w ∈ ball z (1 / 2 : ℝ), Plot (F i) w ∧ P i (F i w) := by
  have ha z : ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in (l : Filter I), ∃ j, ∀ w ∈ ball z r,
      Plot (F i) w ∧ F i w ≫ (p) = 𝟙 _ ∧ F i w ∈ A.region (p) j B := by
    refine ⟨1 / 2,by norm_num,?_⟩
    filter_upwards [hs z] with i hi
    obtain ⟨j,hj⟩ := hi
    exact ⟨j,fun w hw => ⟨(hj w hw).1,(hj w hw).2.1.1,(hj w hw).2.2⟩⟩
  obtain ⟨g,hg⟩ := A.limit_entire (p) l f ha
  have hb z : g z ≫ f = v ∧ g z ≫ (p) = 𝟙 _ := by
    have ht := (hg z).2.along (show Tendsto (fun i : I => (i,z)) (l : Filter I)
      ((l : Filter I) ×ˢ 𝓝 z) from tendsto_id.prodMk tendsto_const_nhds)
    have he : ∀ᶠ i in (l : Filter I), F i z ≫ (p) = 𝟙 _ ∧ F i z ≫ f = u i ∧ P i (F i z) :=
      (hs z).mono fun _ hi => (hi.choose_spec z (mem_ball_self (by norm_num))).2.1
    exact ⟨fixed ((ht.post f).congr (he.mono fun _ h' => h'.2.1)) hv,
      fixed ((ht.post (p)).congr (he.mono fun _ h' => h'.1))
        (fun _ => tendsto_const_nhds)⟩
  refine ⟨g,A.escape (p) (fun z => (hg z).2) h (hc ⟨_,(hb 0).2⟩ (hb 0).1),
    fun z => ⟨(hg z).1,(hb z).1,(hg z).2,?_⟩⟩
  filter_upwards [hs z] with i hi w hw
  have ht := hi.choose_spec w hw
  exact ⟨ht.1,ht.2.1.2.2⟩

end Panels

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
