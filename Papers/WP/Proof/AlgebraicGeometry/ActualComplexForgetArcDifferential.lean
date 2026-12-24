import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcProjected

/-! Reading chart derivatives on scheme-valued arcs and excluding finite unions of proper images. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Arc

open PencilSlice

open MeasureTheory

def speed (p : Jet.D ⟶ Space d) : Model d :=
  fun i => ((Spec.preimage p).hom (MvPolynomial.X i)).snd

theorem speed_line (z v : Model d) : speed (step ≫ line z v) = v := by
  funext i
  rw [speed,first_line]
  rfl

theorem differentiate {T : Scheme.{0}} [IsAffine T] {s : Model e → Point T}
    (p : T ⟶ Space e) [Etale p] (q : T ⟶ Space d) (f : Model e → Model d)
    {x : Model e} (hs : AnalyticPoints s x) (hf : DifferentiableAt ℂ f x)
    (hp : ∀ᶠ z in 𝓝 x, s z ≫ p = param z)
    (hq : ∀ᶠ z in 𝓝 x, s z ≫ q = param (f z))
    (w : Jet.D ⟶ T) (hw : Jet.red ≫ w = s x) (hb : w ≫ p ≫ scalar e = Jet.base) :
    speed (w ≫ q) = fderiv ℂ f x (speed (w ≫ p)) := by
  obtain ⟨v,rfl⟩ := Jet.exhaustive hs p hp w hw hb
  have he : speed (Jet.point hs v ≫ p) = v := by
    funext i
    rw [speed,Jet.space_direction hs v p id hp differentiableAt_id,fderiv_id]
    rfl
  rw [he]
  funext i
  rw [speed,Jet.space_direction hs v q f hq hf]
  rfl

theorem full {I : Type} [Countable I] (f : Model e →L[ℂ] Model d)
    (g : I → Model d →L[ℂ] Model d)
    (h : ∀ z, ∃ i v, g i (f v) = z) : Function.Surjective f := by
  let a : I → Model e →ₗ[ℝ] Model d :=
    fun i => ((g i).comp f).toLinearMap.restrictScalars ℝ
  have hx : ∃ i, Function.Surjective (a i) := by
    by_contra! hn
    have h₁ (i : I) : volume (Set.range (a i)) = 0 :=
      Measure.addHaar_submodule volume (LinearMap.range (a i))
        (mt LinearMap.range_eq_top.mp (hn i))
    have h₂ : (⋃ i, Set.range (a i)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨i,v,hv⟩ := h z
      exact Set.mem_iUnion.mpr ⟨i,v,hv⟩
    have hm := measure_iUnion_null h₁
    rw [h₂] at hm
    exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne volume)) hm
  obtain ⟨i,hi⟩ := hx
  have hg : Function.Surjective (g i).toLinearMap := fun z => by
    obtain ⟨v,hv⟩ := hi z
    exact ⟨f v,hv⟩
  intro y
  obtain ⟨v,hv⟩ := hi (g i y)
  exact ⟨v,LinearMap.injective_iff_surjective.mpr hg hv⟩

end Arc

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
