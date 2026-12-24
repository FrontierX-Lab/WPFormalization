import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyTest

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

theorem from_tests {b : I → Point X} {x : Point X}
    (h : ∀ (T : Scheme.{0}) (j : T ⟶ X) [IsOpenImmersion j] (y : Point T), y ≫ j = x →
      ∀ p : Point T → Prop, (∀ᶠ w in around y, p w) →
        ∀ᶠ i in L, ∃ w, w ≫ j = b i ∧ p w) : Converges b L x := by
  classical
  obtain ⟨T,hT,j,hj,y,hy⟩ := through x
  have _ : Nonempty (Point T) := ⟨y⟩
  let c (i : I) := Classical.epsilon fun w => w ≫ j = b i
  have hc : ∀ᶠ i in L, c i ≫ j = b i := by
    filter_upwards [h T j y hy (fun _ => True) (Eventually.of_forall fun _ => trivial)]
      with i hi
    exact Classical.epsilon_spec (hi.imp fun _ hw => hw.1)
  refine ⟨T,hT,j,c,y,tendsto_around.mp ?_,hy,hc⟩
  apply tendsto_def.mpr
  intro s hs
  filter_upwards [hc,h T j y hy (fun a => a ∈ s) hs] with i hi hi'
  obtain ⟨w,hw,hw'⟩ := hi'
  change c i ∈ s
  exact ((cancel_mono j).mp (hw.trans hi.symm)) ▸ hw'

theorem joint_centre {x : Point X}
    (h : ∀ l : Ultrafilter I, ↑l ≤ L →
      Converges (fun t : I × ℂ => F t.1 t.2) ((l : Filter I) ×ˢ 𝓝 0) x) :
    Converges (fun t : I × ℂ => F t.1 t.2) (L ×ˢ 𝓝 0) x := by
  apply from_tests
  intro T j hj y hy p hp
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  have h₀ : Tendsto Prod.fst (l : Filter (I × ℂ)) L := tendsto_fst.mono_left hl
  have h₂ : Tendsto Prod.snd (l : Filter (I × ℂ)) (𝓝 0) := tendsto_snd.mono_left hl
  have h₃ : Tendsto Prod.fst (l : Filter (I × ℂ)) (l.map Prod.fst : Filter I) := by
    exact le_refl _
  have h₁ : Tendsto (fun t : I × ℂ => (t.1,t.2)) (l : Filter (I × ℂ))
      ((l.map Prod.fst : Filter I) ×ˢ 𝓝 0) :=
    h₃.prodMk h₂
  obtain ⟨d,hd,he⟩ := (h (l.map Prod.fst) h₀).lift j hy
  filter_upwards [h₁.eventually he,h₁.eventually ((tendsto_around.mpr hd).eventually hp)]
    with t ht ht'
  exact ⟨d t,ht,ht'⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
