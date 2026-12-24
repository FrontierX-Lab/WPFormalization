import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphWordConnection

/-! Common coordinates for the actual prescribed graph, with the original
cuff axes, real twists and conjugated primitive cuff subgroups. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.GenuineChildCut WP.Geometry.HyperbolicModel.Axial GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc}
  (W₀ : ClassicalWPSource S)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  (x : PositiveLengths r)
  (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (τ : Fin r → ℝ)

local notation "v₀" e => D.edgeVertex (e,0)
local notation "v₁" e => D.edgeVertex (e,1)
local notation "hull[" v "]" => coreDomain (ρ v).val.hom.range
local notation "ax[" e "," j "]" => prescribedCuffDeck W₀ D st x ρ e j

/-- The original seam maps and both inward frames chosen simultaneously. -/
structure PrescribedGraphFrames where
  frame : Fin r → Fin 2 → SL(2,ℝ)
  sign : Fin r → Fin 2 → ℤ
  motion : Fin r → PSL2
  sign_valid : ∀ e j, sign e j = 1 ∨ sign e j = -1
  axis_exact : ∀ e j, axisSet (ax[e,j]) = range (conjugateAxis (frame e j))
  inward : ∀ e j (z : ℍ), z ∈ hull[D.edgeVertex (e,j)] → 0 ≤ ((frame e j)⁻¹ • z).re
  twist : ∀ e t, motion e • conjugateAxis (frame e 0) t = conjugateAxis (frame e 1) (τ e-t)
  period : ∀ e (k : ℤ), motion e * ((ax[e,0]) ^ sign e 0) ^ k * (motion e)⁻¹ =
    ((ax[e,1]) ^ sign e 1) ^ (-k)
  negative_crossing : ∀ e (z : ℍ), ((frame e 0)⁻¹ • z).re < 0 ↔
    0 < ((frame e 1)⁻¹ • (motion e • z)).re
  positive_crossing : ∀ e (z : ℍ), 0 < ((frame e 0)⁻¹ • z).re ↔
    ((frame e 1)⁻¹ • (motion e • z)).re < 0

private structure LocalSewing (e : Fin r) where
  P : SL(2,ℝ)
  Q : SL(2,ℝ)
  g : PSL2
  s₀ : ℤ
  s₁ : ℤ
  sign₀ : s₀ = 1 ∨ s₀ = -1
  sign₁ : s₁ = 1 ∨ s₁ = -1
  axis₀ : axisSet (ax[e,0]) = range (conjugateAxis P)
  axis₁ : axisSet (ax[e,1]) = range (conjugateAxis Q)
  inward₀ : ∀ z ∈ hull[v₀ e], 0 ≤ (P⁻¹ • z).re
  inward₁ : ∀ z ∈ hull[v₁ e], 0 ≤ (Q⁻¹ • z).re
  twist : ∀ t, g • conjugateAxis P t = conjugateAxis Q (τ e-t)
  period : ∀ k : ℤ, g * ((ax[e,0]) ^ s₀) ^ k * g⁻¹ = ((ax[e,1]) ^ s₁) ^ (-k)
  negative : ∀ z : ℍ, (P⁻¹ • z).re < 0 ↔ 0 < (Q⁻¹ • (g • z)).re
  positive : ∀ z : ℍ, 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (g • z)).re < 0

private theorem localSewing_nonempty (e : Fin r) : Nonempty (LocalSewing W₀ D st x ρ τ e) := by
  obtain ⟨P,Q,g,s₀,s₁,h₀,h₁,hP,hQ,hτ,_,hPeriod,hIn,hOut,hNeg,hPos⟩ :=
    actual_prescribed_tuple_cuff_sewing_with_halfplanes W₀ D st x ρ τ e
  exact ⟨⟨P,Q,g,s₀,s₁,h₀,h₁,hP,hQ,hIn,hOut,hτ,hPeriod,hNeg,hPos⟩⟩

/-- Choose the original local sewing proof for every named edge. -/
def actual_prescribed_graph_frames : PrescribedGraphFrames W₀ D st x ρ τ := by
  let L (e : Fin r) : LocalSewing W₀ D st x ρ τ e :=
    Classical.choice (localSewing_nonempty W₀ D st x ρ τ e)
  let frame (e : Fin r) (j : Fin 2) : SL(2,ℝ) := if j = 0 then (L e).P else (L e).Q
  let sign (e : Fin r) (j : Fin 2) : ℤ := if j = 0 then (L e).s₀ else (L e).s₁
  refine ⟨frame,sign,(fun e => (L e).g), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e j
    fin_cases j
    · exact (L e).sign₀
    · exact (L e).sign₁
  · intro e j
    fin_cases j
    · exact (L e).axis₀
    · exact (L e).axis₁
  · intro e j
    fin_cases j
    · exact (L e).inward₀
    · exact (L e).inward₁
  · exact fun e => (L e).twist
  · exact fun e => (L e).period
  · exact fun e => (L e).negative
  · exact fun e => (L e).positive

variable {W₀ D st x ρ τ}

namespace PrescribedGraphFrames

def placedGroup (q : Fin D.components → PSL2) (v : Fin D.components) : Subgroup PSL2 :=
  (ρ v).val.hom.range.map (MulAut.conj (q v)).toMonoidHom

def placedDeck (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
    (s : Fin r × Fin 2) : PSL2 :=
  q (D.edgeVertex s) * (ax[s.1,s.2]) ^ F.sign s.1 s.2 * (q (D.edgeVertex s))⁻¹

private theorem placedDeck_mem (F : PrescribedGraphFrames W₀ D st x ρ τ)
    (q : Fin D.components → PSL2) (s : Fin r × Fin 2) :
    F.placedDeck q s ∈ placedGroup (ρ := ρ) q (D.edgeVertex s) := by
  have hMem : ax[s.1,s.2] ∈ (ρ (D.edgeVertex s)).val.hom.range := ⟨_,rfl⟩
  exact ⟨_,Subgroup.zpow_mem _ hMem (F.sign s.1 s.2),rfl⟩

def forward (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
    (e : Fin r) : PSL2 := q (v₁ e) * F.motion e * (q (v₀ e))⁻¹

def directed (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
    (s : Fin r × Fin 2) : PSL2 := if s.2 = 0 then (F.forward q s.1)⁻¹ else F.forward q s.1

private theorem forward_conjugates (F : PrescribedGraphFrames W₀ D st x ρ τ)
    (q : Fin D.components → PSL2) (e : Fin r) :
    F.forward q e * F.placedDeck q (e,0) * (F.forward q e)⁻¹ = (F.placedDeck q (e,1))⁻¹ := by
  have h := F.period e 1
  simp only [zpow_one,zpow_neg_one] at h
  rw [show F.forward q e * F.placedDeck q (e,0) * (F.forward q e)⁻¹ =
      q (v₁ e) * (F.motion e * (ax[e,0])^F.sign e 0 * (F.motion e)⁻¹) * (q (v₁ e))⁻¹ by
    unfold forward placedDeck; dsimp only; group]
  rw [h]
  unfold placedDeck
  dsimp only
  group

private theorem directed_conjugates (F : PrescribedGraphFrames W₀ D st x ρ τ)
    (q : Fin D.components → PSL2) (s : Fin r × Fin 2) :
    F.directed q s * F.placedDeck q (s.1,s.2.rev) * (F.directed q s)⁻¹ = (F.placedDeck q s)⁻¹ := by
  obtain ⟨e,j⟩ := s
  fin_cases j
  · change (F.forward q e)⁻¹ * F.placedDeck q (e,1) * ((F.forward q e)⁻¹)⁻¹ =
      (F.placedDeck q (e,0))⁻¹
    rw [show F.placedDeck q (e,1) = ((F.placedDeck q (e,1))⁻¹)⁻¹ from (inv_inv _).symm,
      ← F.forward_conjugates q e]
    group
  · exact F.forward_conjugates q e

/-- Directed sewing transports the signed primitive of the opposite side
to the inverse primitive on the incoming side. -/
theorem native_directed_conjugate_cuff (F : PrescribedGraphFrames W₀ D st x ρ τ)
    (q : Fin D.components → PSL2) (e : Fin r × Fin 2) :
    F.directed q e * F.placedDeck q (e.1,e.2.rev) * (F.directed q e)⁻¹ =
      (F.placedDeck q e)⁻¹ :=
  F.directed_conjugates q e

/-- The actual frame motions realize the algebra of named seam words. -/
def nativeAlgebra (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2) :
    GraphSeam.Algebra (Fin D.components) (Fin r × Fin 2) PSL2 where
  origin := D.edgeVertex
  reverse e := (e.1,e.2.rev)
  reverse_reverse e := by simp
  group := placedGroup (ρ := ρ) q
  cuff e := Subgroup.zpowers (F.placedDeck q e)
  cuff_le e := Subgroup.zpowers_le.mpr (F.placedDeck_mem q e)
  transition := F.directed q
  transition_reverse e := by
    obtain ⟨e,j⟩ := e
    fin_cases j <;> simp [directed]
  cuff_conjugate e y hy := by
    obtain ⟨k,rfl⟩ := hy
    refine ⟨-k,?_⟩
    have h := map_zpow (MulAut.conj (F.directed q e)).toMonoidHom (F.placedDeck q (e.1,e.2.rev)) k
    change F.directed q e * (F.placedDeck q (e.1,e.2.rev)) ^ k * (F.directed q e)⁻¹ =
      (F.directed q e * F.placedDeck q (e.1,e.2.rev) * (F.directed q e)⁻¹) ^ k at h
    rw [F.directed_conjugates q e, inv_zpow] at h
    simpa only [zpow_neg] using h.symm

/-- Every original vertex pair is connected by identity-evaluating words
in the common coordinate, with the zero-length trivial route allowed. -/
theorem exists_placed_graph_identity_routes (F : PrescribedGraphFrames W₀ D st x ρ τ)
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components) :
    ∃ q : Fin D.components → PSL2, q root = 1 ∧
      ∀ a b, ∃ p : Word (F.nativeAlgebra q) a b, p.eval = 1 := by
  obtain ⟨T,_,hT,label,q,hLabel,hRoot,hq⟩ := labelled_spanning_tree_placement D hConn root F.motion
  refine ⟨q,hRoot,actual_spanning_tree_identity_words D (F.nativeAlgebra q) (fun _ => rfl)
    (fun _ => rfl) T hT label hLabel ?_⟩
  intro e j
  have hF : F.forward q (label e) = 1 := by simp only [forward,hq e,mul_inv_cancel]
  fin_cases j <;> simp [nativeAlgebra,directed,hF]

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
