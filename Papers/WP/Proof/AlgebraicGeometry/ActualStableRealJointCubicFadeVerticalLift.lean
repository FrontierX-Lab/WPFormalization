import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalDeriv

/-! Holomorphic lift of vertical base tangents that fixes a point of the old fibre. -/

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

variable {z : ℂ} {v : Model e}

def fixedPart (f : Model e × ℂ → Model d × ℂ) (v : Model e) (a : Model e × ℂ) : ℂ :=
  -(fderiv ℂ f a (v, 0)).2 / (fderiv ℂ f a (0, 1)).2

theorem fixedPart_analytic {f : Model e × ℂ → Model d × ℂ} (v : Model e)
    (hf : AnalyticAt ℂ f a) (hn : (fderiv ℂ f a (0, 1)).2 ≠ 0) :
    AnalyticAt ℂ (fixedPart f v) a := by
  have h (w : Model e × ℂ) : AnalyticAt ℂ (fun t => (fderiv ℂ f t w).2) a :=
    analyticAt_snd.comp (((ContinuousLinearMap.apply ℂ (Model d × ℂ) w).analyticAt _).comp
      hf.fderiv)
  exact (h (v, 0)).neg.div (h (0, 1)) hn

theorem fixedPart_iff {f : Model e × ℂ → Model d × ℂ}
    (hn : (fderiv ℂ f a (0, 1)).2 ≠ 0) (w : Model e × ℂ) :
    (fderiv ℂ f a w).2 = 0 ↔ w.2 = fixedPart f w.1 a := by
  let A := fderiv ℂ f a
  have he : A w = A (w.1, 0) + w.2 • A (0, 1) := by
    rw [← map_smul,← map_add]
    simp
  change (A w).2 = 0 ↔ w.2 = -(A (w.1, 0)).2 / (A (0, 1)).2
  rw [he]
  change (A (w.1, 0)).2 + w.2 * (A (0, 1)).2 = 0 ↔ _
  rw [eq_div_iff hn,add_comm,add_eq_zero_iff_eq_neg]

variable [Smooth (Q.curve i x).prestable.projection]
local notation "f₀" => c ∘ image F i H

theorem image_nonzero (h : System.FamilyGerm (P := Q) (j := i) H s (x, z))
    (h' : System.FamilyGerm (P := P) (j := F.onIndex i) J c b)
    (e₀ : F.image i H (x, z) = J b) :
    (fderiv ℂ (f₀) (x, z) (0, 1)).2 ≠ 0 := by
  have hf := (F.image_germ i h h' e₀).1.differentiableAt
  have hg := (hasDerivAt_const z x).prodMk (hasDerivAt_id' z)
  have hp := hf.hasFDerivAt.comp_hasDerivAt z hg
  have hs : HasDerivAt (fun t => (c (F.image i H (x, t))).2)
      (fderiv ℂ (f₀) (x, z) (0, 1)).2 z := hp.snd
  have he := hs.deriv
  exact fun h₀ => F.image_deriv i h h' e₀ (he.trans h₀)

theorem image_kernel (h : System.FamilyGerm (P := Q) (j := i) H s (x, z))
    (h' : System.FamilyGerm (P := P) (j := F.onIndex i) J c b)
    (e₀ : F.image i H (x, z) = J b) (w : Model e × ℂ)
    (hv : fderiv ℂ (F.onChart i) x w.1 = 0) :
    fderiv ℂ (f₀) (x, z) w = 0 ↔ w.2 = fixedPart (f₀) w.1 (x, z) := by
  obtain ⟨ha,_,he⟩ := F.image_germ i h h' e₀
  have hm := (F.analytic i _ h.1.self_of_nhds.1).differentiableAt
  have h₁ : Prod.fst ∘ (f₀) =ᶠ[𝓝 (x, z)] F.onChart i ∘ Prod.fst :=
    he.mono fun _ ht => ht.2
  have h₂ := DFunLike.congr_fun (h₁.fderiv_eq (𝕜 := ℂ)) w
  rw [fderiv_comp _ differentiableAt_fst ha.differentiableAt,
    fderiv_comp _ hm differentiableAt_fst,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,fderiv_fst,fderiv_fst] at h₂
  have h₃ : (fderiv ℂ (f₀) (x, z) w).1 = 0 := h₂.trans hv
  rw [← fixedPart_iff (F.image_nonzero i h h' e₀)]
  exact ⟨fun hw => congrArg Prod.snd hw,fun hw => Prod.ext h₃ hw⟩

theorem image_lift (h : System.FamilyGerm (P := Q) (j := i) H s (x, z))
    (h' : System.FamilyGerm (P := P) (j := F.onIndex i) J c b)
    (e₀ : F.image i H (x, z) = J b) (hv : fderiv ℂ (F.onChart i) x v = 0) :
    AnalyticAt ℂ (fixedPart (f₀) v) (x, z) ∧
      fderiv ℂ (f₀) (x, z) (v, fixedPart (f₀) v (x, z)) = 0 :=
  ⟨fixedPart_analytic v (F.image_germ i h h' e₀).1 (F.image_nonzero i h h' e₀),
    (F.image_kernel i h h' e₀ _ hv).2 rfl⟩

variable {H' : Model e × ℂ → Point (Q.family i).family.prestable.curve}
    {s' : Point (Q.family i).family.prestable.curve → Model e × ℂ} {z' : ℂ}
    {J' : Model d × ℂ → Point (P.family (F.onIndex i)).family.prestable.curve}
    {c' : Point (P.family (F.onIndex i)).family.prestable.curve → Model d × ℂ}
    {b' : Model d × ℂ}
local notation "f₁" => c' ∘ image F i H'

theorem image_lift_change (h : System.FamilyGerm (P := Q) (j := i) H s (x, z))
    (h' : System.FamilyGerm (P := P) (j := F.onIndex i) J c b)
    (e₀ : F.image i H (x, z) = J b) (hv : fderiv ℂ (F.onChart i) x v = 0)
    (g : System.FamilyGerm (P := Q) (j := i) H' s' (x, z'))
    (g' : System.FamilyGerm (P := P) (j := F.onIndex i) J' c' b')
    (e₁ : F.image i H' (x, z') = J' b') (e₂ : H (x, z) = H' (x, z')) :
    fderiv ℂ (s' ∘ H) (x, z) (v, fixedPart (f₀) v (x, z)) =
      (v, fixedPart (f₁) v (x, z')) := by
  let w := (v, fixedPart (f₀) v (x, z))
  let u := fderiv ℂ (s' ∘ H) (x, z) w
  obtain ⟨hf,hf₀,hf₁⟩ := F.image_germ i h h' e₀
  obtain ⟨hr,hr₀,hr₁⟩ := h.transition g e₂
  have ht : J b = J' b' := by
    rw [← e₀,← e₁,image,image,e₂]
  have hk : AnalyticAt ℂ (c' ∘ J) ((f₀) (x, z)) := by
    rw [hf₀]
    exact (h'.transition g' ht).1
  have hm : AnalyticAt ℂ (f₁) ((s' ∘ H) (x, z)) := by
    rw [hr₀]
    exact (F.image_germ i g g' e₁).1
  have he : (f₁) ∘ (s' ∘ H) =ᶠ[𝓝 (x, z)] (c' ∘ J) ∘ (f₀) := by
    filter_upwards [hr₁,hf₁] with t ht₀ ht₁
    change c' (F.total i ((s' ∘ H) t).1 (H' ((s' ∘ H) t))) = c' (J ((f₀) t))
    rw [ht₀.1,ht₀.2,ht₁.1]
    rfl
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℂ)) w
  rw [fderiv_comp _ hm.differentiableAt hr.differentiableAt,
    fderiv_comp _ hk.differentiableAt hf.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hr₀,show fderiv ℂ (f₀) (x, z) w = 0 from
      (F.image_lift i h h' e₀ hv).2,map_zero] at hd
  have he₁ : Prod.fst ∘ (s' ∘ H) =ᶠ[𝓝 (x, z)] Prod.fst := hr₁.mono fun _ ht' => ht'.2
  have hu := DFunLike.congr_fun (he₁.fderiv_eq (𝕜 := ℂ)) w
  rw [fderiv_comp _ differentiableAt_fst hr.differentiableAt,ContinuousLinearMap.comp_apply,
    fderiv_fst,fderiv_fst] at hu
  have hu₀ : u.1 = v := hu
  have hu₁ := (F.image_kernel i g g' e₁ u (by rw [hu₀,hv])).1 hd
  rw [hu₀] at hu₁
  exact Prod.ext hu₀ hu₁

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
