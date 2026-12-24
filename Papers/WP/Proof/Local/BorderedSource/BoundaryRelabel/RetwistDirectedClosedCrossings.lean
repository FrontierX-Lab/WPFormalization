import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedGraphPhysicalRetwist
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphAxes

/-! Both directions of every closed chamber return agree once the actual
named phases are fixed in the original two seam frames. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.Geometry.HyperbolicModel.Axial GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (s t : Fin r → ℝ)
  (q₀ q₁ : Fin D.components → PSL2) (M : Fin D.components → ℍ → ℍ)

local notation "F₀" => (F.physicalRetwist s)
local notation "F₁" => (F.physicalRetwist t)
local notation "V[" e "]" => D.edgeVertex e
local notation "R[" e "]" => (e.1,e.2.rev)
local notation "P[" q ";" e ";" a "]" => (q (V[e]) • conjugateAxis (F.frame e.1 e.2) a)
local notation "C[" i "]" => placedClosedCore (ρ := ρ) q₀ i

/-- The named boundary shifts give the actual two directed seam equations
whenever a point and its old seam image both belong to the closed pieces. -/
theorem physicalRetwist_directed_closed_crossings
    (h₀ : ∀ (e : Fin r) (a : ℝ), M (V[(e,0)]) P[q₀;(e,0);a] = P[q₁;(e,0);a])
    (h₁ : ∀ (e : Fin r) (a : ℝ), M (V[(e,1)]) P[q₀;(e,1);a] = P[q₁;(e,1);(a+t e-s e)])
    (e : Fin r × Fin 2) (z : ℍ)
    (hz : z ∈ C[V[R[e]]]) (he : (F₀).directed q₀ e • z ∈ C[V[e]]) :
    M (V[e]) ((F₀).directed q₀ e • z) = (F₁).directed q₁ e • M (V[R[e]]) z := by
  have hAxis := ((F₀).one_crossing_on_the_original_cuffs q₀ e z hz he).1
  have hFwd₀ (i : Fin r) (a : ℝ) :
      (F₀).forward q₀ i • P[q₀;(i,0);a] = P[q₀;(i,1);(τ i+s i-a)] := by
    have h := (F₀).twist i a
    change (F₀).motion i • conjugateAxis (F.frame i 0) a =
      conjugateAxis (F.frame i 1) (τ i+s i-a) at h
    simp only [forward,mul_smul,inv_smul_smul,h]
  have hFwd₁ (i : Fin r) (a : ℝ) :
      (F₁).forward q₁ i • P[q₁;(i,0);a] = P[q₁;(i,1);(τ i+t i-a)] := by
    have h := (F₁).twist i a
    change (F₁).motion i • conjugateAxis (F.frame i 0) a =
      conjugateAxis (F.frame i 1) (τ i+t i-a) at h
    simp only [forward,mul_smul,inv_smul_smul,h]
  have hForward (i : Fin r) (a : ℝ) :
      M (V[(i,1)]) ((F₀).forward q₀ i • P[q₀;(i,0);a]) =
        (F₁).forward q₁ i • M (V[(i,0)]) P[q₀;(i,0);a] := by
    rw [hFwd₀,h₁,h₀,hFwd₁]
    congr 2
    ring
  obtain ⟨i,j⟩ := e
  fin_cases j
  · change z ∈ (F₀).placedAxis q₀ (i,1) at hAxis
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hAxis
    change M (V[(i,0)]) (((F₀).forward q₀ i)⁻¹ • P[q₀;(i,1);a]) =
      ((F₁).forward q₁ i)⁻¹ • M (V[(i,1)]) P[q₀;(i,1);a]
    have h : (F₀).forward q₀ i • P[q₀;(i,0);(τ i+s i-a)] = P[q₀;(i,1);a] := by
      rw [hFwd₀,sub_sub_cancel]
    have hBack := congrArg (fun z : ℍ => ((F₁).forward q₁ i)⁻¹ • z)
      (hForward i (τ i+s i-a))
    rw [h,inv_smul_smul] at hBack
    rw [← h,inv_smul_smul] at ⊢
    rw [h]
    exact hBack.symm
  · change z ∈ (F₀).placedAxis q₀ (i,0) at hAxis
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := hAxis
    exact hForward i a

#print axioms physicalRetwist_directed_closed_crossings

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
