import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalPlot

/-! Nonvanishing of the fibre differential on the smooth locus of the forgetful family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract
local notation "k" => Spec (CommRingCat.of ℂ)
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
namespace Projection

open Fibre Fibre.Position
open Tail SepTree.Cutting

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)

local notation "L" => Landing.chart (F i)
local notation "X" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Q.family i)))
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Q.family i)))
local notation "T" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable
    (StableMarkedFamilyOver.family (P.family (onIndex F i))))
local notation "r" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable
    (StableMarkedFamilyOver.family (P.family (onIndex F i))))
variable {x : Model e}
variable {H : Model e × ℂ → Point (Q.family i).family.prestable.curve}
    {s : Point (Q.family i).family.prestable.curve → Model e × ℂ} {a : Model e × ℂ}
variable {J : Model d × ℂ → Point (P.family (F.onIndex i)).family.prestable.curve}
    {c : Point (P.family (F.onIndex i)).family.prestable.curve → Model d × ℂ}
    {b : Model d × ℂ}

open StableReal.Joint.Surface.Realizable
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.Local.ConformalWitness.FilledComplex

variable [Smooth (Q.curve i x).prestable.projection]

theorem total_injective (hx : x ∈ (Q i).coordinates.domain)
    {p q : Point X} (hp : p ≫ pr = (Q i).coordinates.point x)
    (hq : q ≫ pr = (Q i).coordinates.point x) (he : F.total i x p = F.total i x q) :
    p = q := by
  let B := F.fixed i hx (𝟙 _)
  let _ : Smooth B.source.prestable.projection :=
    inferInstanceAs (Smooth (Q.curve i x).prestable.projection)
  let _ := smooth_contract_iso hr B
  let y : Point (Q.family i).base := (Q i).coordinates.point x
  let u := pullback.lift p (𝟙 k) (show p ≫ pr = 𝟙 _ ≫ y from
    hp.trans (Category.id_comp _).symm)
  let v := pullback.lift q (𝟙 k) (show q ≫ pr = 𝟙 _ ≫ y from
    hq.trans (Category.id_comp _).symm)
  have hu : u ≫ (Q.curve i x).prestable.projection = 𝟙 _ := pullback.lift_snd _ _ _
  have hv : v ≫ (Q.curve i x).prestable.projection = 𝟙 _ := pullback.lift_snd _ _ _
  have e₁ := F.total_fibre i hx u hu
  have e₂ := F.total_fibre i hx v hv
  rw [pullback.lift_fst] at e₁ e₂
  have eu : u = v := by
    apply (cancel_mono B.contract).mp
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc]
      exact e₁.symm.trans (he.trans e₂)
    rw [Category.assoc,Category.assoc]
    change u ≫ B.contract ≫ (P.curve _ _).prestable.projection =
      v ≫ B.contract ≫ (P.curve _ _).prestable.projection
    rw [B.over_base]
    exact hu.trans hv.symm
  exact (pullback.lift_fst _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst (pr) y) eu).trans (pullback.lift_fst _ _ _))

variable {z : ℂ}

theorem image_deriv (h : System.FamilyGerm (P := Q) (j := i) H s (x, z))
    (h' : System.FamilyGerm (P := P) (j := F.onIndex i) J c b)
    (e₀ : F.image i H (x, z) = J b) :
    deriv (fun t => (c (F.image i H (x, t))).2) z ≠ 0 := by
  obtain ⟨ha,_,hc⟩ := F.image_germ i h h' e₀
  have ht : Tendsto (fun t => (x, t)) (𝓝 z) (𝓝 (x, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hu : AnalyticAt ℂ (fun t => (c (F.image i H (x, t))).2) z :=
    (analyticAt_snd.comp ha).comp (analyticAt_const.prod analyticAt_id)
  apply Uniformization.deriv_ne_zero_of_injOn hu (ht.eventually (hc.and (h.1.and h.2.1)))
  intro u hu₀ v hv₀ h₀
  have he : (c ∘ F.image i H) (x, u) = (c ∘ F.image i H) (x, v) :=
    Prod.ext (hu₀.1.2.trans hv₀.1.2.symm) h₀
  have he' := hu₀.1.1.symm.trans ((congrArg J he).trans hv₀.1.1)
  have hh := F.total_injective i hu₀.2.1.1 hu₀.2.1.2 hv₀.2.1.2 he'
  exact congrArg Prod.snd (hu₀.2.2.symm.trans ((congrArg s hh).trans hv₀.2.2))

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
