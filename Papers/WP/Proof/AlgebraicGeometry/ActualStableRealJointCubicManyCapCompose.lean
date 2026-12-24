import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapLabels

/-! The relabelled closed forms compose in the order of their chart maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open JointCap
variable {m : ℕ}
open Transfer

variable {d k : ℕ} {ι : Type} {Y : ι → Family g n}
    [∀ i, LocallyOfFiniteType (Y i).ground] {P : Pieces Y d}
    (R : P.Pairs) (ha : StableMarkedFamilyOver.chartAtlas Y)
    (hr : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))

local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R

theorem relabel_comp {A B C : StableMarkedCurveFamily K g n} {σ τ : Equiv.Perm (Fin n)}
    (e : A ⟶ relabelStableFamily B σ) (f : B ⟶ relabelStableFamily C τ) :
    Nonempty (A ⟶ relabelStableFamily C (σ.trans τ)) := by
  let a : A.prestable.curve ≅ B.prestable.curve := e.iso
  let b : B.prestable.curve ≅ C.prestable.curve := f.iso
  have ha : a.hom ≫ B.prestable.projection = A.prestable.projection := e.hom_over
  have hb : b.hom ≫ C.prestable.projection = B.prestable.projection := f.hom_over
  refine ⟨⟨a ≪≫ b, ?_, fun i => ?_⟩⟩
  · change (a.hom ≫ b.hom) ≫ C.prestable.projection = _
    rw [Category.assoc,hb,ha]
  have hm : A.prestable.marks i ≫ a.hom = B.prestable.marks (σ i) := e.marks _
  rw [Iso.trans_hom,← Category.assoc,hm]
  exact f.marks (σ i)

theorem moved_comp (τ : Equiv.Perm (Fin n)) (w : (D).closedForms k) :
    movedClosed R ha hr (σ.trans τ) k w =
      movedClosed R ha hr σ k (movedClosed R ha hr τ k w) := by
  apply Subtype.ext
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ (D).chart i
  · obtain ⟨j,f,hf⟩ := across_exists R ha hr σ hx
    have h := hf.self_of_nhds
    obtain ⟨l,b,hb⟩ := across_exists R ha hr τ h.2.1
    have h' := hb.self_of_nhds
    have ht : Across R (σ.trans τ) i l (b ∘ f) x := by
      refine ⟨h'.1.comp x h.1,h'.2.1,?_⟩
      filter_upwards [h.2.2,h.1.continuousAt.eventually h'.2.2] with y h₁ h₂
      exact relabel_comp h₁.some h₂.some
    change movedValue R ha hr (σ.trans τ) w.val i x =
      movedValue R ha hr σ (moved R ha hr τ w.val) i x
    rw [moved_read _ _ _ _ _ hx ht,moved_read _ _ _ _ _ hx h,
      fderiv_comp x (h'.1.differentiableAt (by simp)) (h.1.differentiableAt (by simp))]
    exact congrArg (fun z : OpenSmoothChartArrows.ModelForm (V) k =>
      z.compContinuousLinearMap (fderiv ℝ f x))
      (moved_read R ha hr τ w.val h.2.1 h').symm
  exact ((movedClosed R ha hr (σ.trans τ) k w).val.property.2.1 i x hx).trans
    ((movedClosed R ha hr σ k (movedClosed R ha hr τ k w)).val.property.2.1 i x hx).symm

theorem moved_refl (w : (D).closedForms k) :
    movedClosed R ha hr (Equiv.refl _) k w = w := by
  apply Subtype.ext
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ (D).chart i
  · have h : Across R (Equiv.refl _) i i id x :=
      ⟨contDiffAt_id,hx,Eventually.of_forall fun _ => ⟨𝟙 _⟩⟩
    change movedValue R ha hr (Equiv.refl _) w.val i x = _
    rw [moved_read _ _ _ _ _ hx h,fderiv_id]
    rfl
  exact ((movedClosed R ha hr (Equiv.refl _) k w).val.property.2.1 i x hx).trans
    (w.val.property.2.1 i x hx).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
