import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphAxes

/-! Literal oriented seam compatibility when both the geodesic length and
the physical phase change. The rescaling uses the same original period. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel.Axial

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x₀ x₁ : PositiveLengths r}
  {ρ₀ : ∀ c, PieceRepresentation W₀ D st x₀.val c}
  {ρ₁ : ∀ c, PieceRepresentation W₀ D st x₁.val c} {τ₀ τ₁ : Fin r → ℝ}
  (F₀ : PrescribedGraphFrames W₀ D st x₀ ρ₀ τ₀) (F₁ : PrescribedGraphFrames W₀ D st x₁ ρ₁ τ₁)
  (q₀ q₁ : Fin D.components → PSL2) (M : Fin D.components → ℍ → ℍ)

local notation "V[" e "]" => D.edgeVertex e
local notation "R[" e "]" => (e.1,e.2.rev)
local notation "L₀[" e ";" a "]" => (q₀ (V[e]) • conjugateAxis (F₀.frame e.1 e.2) a)
local notation "L₁[" e ";" a "]" => (q₁ (V[e]) • conjugateAxis (F₁.frame e.1 e.2) a)
local notation "C[" i "]" => placedClosedCore (ρ := ρ₀) q₀ i

/-- The positive length rescaling of one side and the corresponding real
phase on its opposite side give the same actual directed closed crossing. -/
theorem variable_length_directed_closed_crossings
    (h₀ : ∀ (e : Fin r) (a : ℝ), M (V[(e, 0)]) L₀[(e, 0);a] =
      L₁[(e, 0);(x₁.val e / x₀.val e) * a])
    (h₁ : ∀ (e : Fin r) (a : ℝ), M (V[(e, 1)]) L₀[(e, 1);a] =
      L₁[(e, 1);(x₁.val e / x₀.val e) * a + τ₁ e - (x₁.val e / x₀.val e) * τ₀ e])
    (e : Fin r × Fin 2) (z : ℍ)
    (hz : z ∈ C[V[R[e]]]) (he : F₀.directed q₀ e • z ∈ C[V[e]]) :
    M (V[e]) (F₀.directed q₀ e • z) = F₁.directed q₁ e • M (V[R[e]]) z := by
  have hAxis := (F₀.one_crossing_on_the_original_cuffs q₀ e z hz he).1
  have hFwd₀ (i : Fin r) (a : ℝ) :
      F₀.forward q₀ i • L₀[(i, 0);a] = L₀[(i, 1);τ₀ i - a] := by
    simp only [forward,mul_smul,inv_smul_smul,F₀.twist]
  have hFwd₁ (i : Fin r) (a : ℝ) :
      F₁.forward q₁ i • L₁[(i, 0);a] = L₁[(i, 1);τ₁ i - a] := by
    simp only [forward,mul_smul,inv_smul_smul,F₁.twist]
  have hForward (i : Fin r) (a : ℝ) :
      M (V[(i, 1)]) (F₀.forward q₀ i • L₀[(i, 0);a]) =
        F₁.forward q₁ i • M (V[(i, 0)]) L₀[(i, 0);a] := by
    rw [hFwd₀,h₁,h₀,hFwd₁]
    congr 2
    ring
  obtain ⟨i,j⟩ := e
  fin_cases j
  · change z ∈ F₀.placedAxis q₀ (i, 1) at hAxis
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hAxis
    change M (V[(i, 0)]) ((F₀.forward q₀ i)⁻¹ • L₀[(i, 1);a]) =
      (F₁.forward q₁ i)⁻¹ • M (V[(i, 1)]) L₀[(i, 1);a]
    have hf : F₀.forward q₀ i • L₀[(i, 0);τ₀ i - a] = L₀[(i, 1);a] := by
      rw [hFwd₀,sub_sub_cancel]
    have hb := congrArg (fun z : ℍ => (F₁.forward q₁ i)⁻¹ • z) (hForward i (τ₀ i - a))
    rw [hf,inv_smul_smul] at hb
    rw [← hf,inv_smul_smul,hf]
    exact hb.symm
  · change z ∈ F₀.placedAxis q₀ (i, 0) at hAxis
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hAxis
    exact hForward i a

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
