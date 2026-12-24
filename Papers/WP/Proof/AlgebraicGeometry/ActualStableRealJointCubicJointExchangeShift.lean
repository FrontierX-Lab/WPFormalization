import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangeInverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangeDensity

/-! Glue the two scalar densities across all arrows of the doubled atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces Forget Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows MeasureTheory WP.External
open Physical.SmoothCurves Physical.Boundary Weak
open Sparse

namespace Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} (hr : 2 < 2 * g + n)

local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "W₂" => heightWeight (hr := hr)

variable {hr} (τ : Equiv.Perm (Fin (n + 1)))
local notation "R₀" => Relabel.pairs τ (arrows hr) (StableReal.atlas hr₁) hr₁
local notation "D₀" => realDiagram R₀
local notation "I₀" => Index (Relabel.copies τ (families hr₁))

def MixedDensity (F F' : J₀ → V → ℝ) : Prop :=
  ∀ (i j : J₀) (φ : V → V) (x : V), x ∈ (Y₀).chart i → PairPath (hr := hr) τ i j φ x →
    F i x = (fderiv ℝ φ x).det * F' j (φ x)

def combineDensity (F F' : J₀ → V → ℝ) (i : I₀) : V → ℝ :=
  if i.1.1 then F (Relabel.forget τ i) else F' (Relabel.forget τ i)

variable {F F' : Index (families (stable_succ hr)) → RealModel (WP.dimension g (n + 1)) → ℝ}

theorem mixed_forward (h : MixedDensity (hr := hr) τ F F') (e : Arrow R₀) {x : V}
    (hx : x ∈ (D₀).overlap e) (i j : J₀)
    (ha : e.i = Relabel.index τ true i) (hb : e.j = Relabel.index τ false j) :
    F i x = (fderiv ℝ ((D₀).arrow e) x).det * F' j ((D₀).arrow e x) := by
  have h₁ : x ∈ (D₀).chart e.i := (D₀).overlapSub e hx
  have h₂ : (D₀).arrow e x ∈ (D₀).chart e.j := (D₀).mapsTo e hx
  rw [ha] at h₁
  rw [hb] at h₂
  refine h i j _ x h₁ ⟨((D₀).smooth e).contDiffAt (((D₀).overlapOpen _).mem_nhds hx),
    h₂,?_,Area.derivative_rotate e hx,?_⟩
  · exact (injective_iff_map_eq_zero _).mpr fun v hv =>
      Classical.byContradiction fun hn => Area.derivative_ne_zero e hx hn hv
  filter_upwards [((D₀).overlapOpen _).mem_nhds hx] with y hy
  have he := Transfer.rel_arrow e hy
  rw [ha,hb] at he
  exact he

theorem mixed_backward (h : MixedDensity (hr := hr) τ F F') (e : Arrow R₀) {x : V}
    (hx : x ∈ (D₀).overlap e) (i j : J₀)
    (ha : e.i = Relabel.index τ false i) (hb : e.j = Relabel.index τ true j) :
    F' i x = (fderiv ℝ ((D₀).arrow e) x).det * F j ((D₀).arrow e x) := by
  have h₁ : x ∈ (D₀).chart e.i := (D₀).overlapSub e hx
  have h₂ : (D₀).arrow e x ∈ (D₀).chart e.j := (D₀).mapsTo e hx
  rw [ha] at h₁
  rw [hb] at h₂
  obtain ⟨ψ,hψ,he,hd,hi,hr',hm⟩ := inverse_arrow e hx
  rw [ha,hb] at hm
  have hh := h j i ψ ((D₀).arrow e x) h₂ ⟨hψ,he.symm ▸ h₁,hi,hr',hm⟩
  rw [hh, ← mul_assoc, hd, one_mul, he]

theorem combined_shift (hF : FullDensity (hr := hr) F) (hF' : FullDensity (hr := hr) F')
    (h : MixedDensity (hr := hr) τ F F') (e : Arrow R₀) (x : V) (hx : x ∈ (D₀).overlap e) :
    combineDensity (hr := hr) τ F F' e.i x =
      (fderiv ℝ ((D₀).arrow e) x).det * combineDensity (hr := hr) τ F F' e.j ((D₀).arrow e x) := by
  rcases e with ⟨⟨⟨b,i⟩,p⟩,⟨⟨c,j⟩,q⟩,u,v,w,hp,hq,hl,hr'⟩
  cases b <;> cases c
  · exact hF'.2 ⟨⟨i,p⟩,⟨j,q⟩,u,v,w,hp,hq,hl,hr'⟩ x hx
  · exact mixed_backward τ h _ hx ⟨i,p⟩ ⟨j,q⟩ rfl rfl
  · exact mixed_forward τ h _ hx ⟨i,p⟩ ⟨j,q⟩ rfl rfl
  exact hF.2 ⟨⟨i,p⟩,⟨j,q⟩,u,v,w,hp,hq,hl,hr'⟩ x hx

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
