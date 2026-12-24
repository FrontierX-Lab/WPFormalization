import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransition

/-! Complex limits in distinct coordinate disks agree in the separated old curve. -/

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

open Metric

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D E : Disk p)

theorem local_limit {I : Type} {l : Filter I} {u : I → ℂ} {x : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) D.r) (hu : Tendsto u l (𝓝 x)) :
    PointLimit (fun z => D.localPoint (u z)) l (D.localPoint x) := by
  intro r
  have h := (show RegularNear _ _ from D.A.analytic _ (D.inside _ hx)).self_of_nhds r
  exact h.continuousAt.tendsto.comp (D.coord_analytic.continuousAt.tendsto.comp hu)

theorem same_limit [IsSeparated p] {I : Type} {l : Ultrafilter I}
    {u v : I → ℂ} {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) D.r)
    (hy : y ∈ closedBall (0 : ℂ) E.r) (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    (he : ∀ᶠ i in (l : Filter I), D.point (u i) = E.point (v i)) :
    D.point x = E.point y := by
  let f := pullback.mapDesc D.j E.j p
  let _ : IsAffine (pullback D.j E.j) := isAffine_of_isAffineHom f
  classical
  have ha : ∀ᶠ i in (l : Filter I), ∃ b : Point (pullback D.j E.j),
      b ≫ pullback.fst D.j E.j = D.localPoint (u i) ∧
      b ≫ pullback.snd D.j E.j = E.localPoint (v i) :=
    he.mono fun i h => ⟨pullback.lift _ _ h,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩
  let _ : Nonempty (Point (pullback D.j E.j)) := ⟨ha.exists.choose_spec.choose⟩
  let b := fun i => Classical.epsilon fun w : Point (pullback D.j E.j) =>
    w ≫ pullback.fst D.j E.j = D.localPoint (u i) ∧
    w ≫ pullback.snd D.j E.j = E.localPoint (v i)
  have hb : ∀ᶠ i in (l : Filter I), b i ≫ pullback.fst D.j E.j = D.localPoint (u i) ∧
      b i ≫ pullback.snd D.j E.j = E.localPoint (v i) :=
    ha.mono fun _ h => Classical.epsilon_spec h
  have h := finite_pair_limit (w := b) (l := l) (x := D.localPoint x) (y := E.localPoint y) f
  have h₁ : f ≫ pullback.fst (D.j ≫ p) (E.j ≫ p) = pullback.fst D.j E.j := by simp [f]
  have h₂ : f ≫ pullback.snd (D.j ≫ p) (E.j ≫ p) = pullback.snd D.j E.j := by simp [f]
  rw [h₁,h₂] at h
  obtain ⟨w,_,h₃,h₄⟩ := h ((D.local_limit hx hu).congr (hb.mono fun _ h => h.1.symm))
    ((E.local_limit hy hv).congr (hb.mono fun _ h => h.2.symm))
  rw [point,point,← h₃,← h₄,Category.assoc,Category.assoc,pullback.condition]

end Disk


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
