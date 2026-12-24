import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedContinuousRetwistAlgebra
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ClosedSeamRegluing

/-! The actual continuous-word marking transports each named stable letter
and each fixed original vertex holonomy to the exact corresponding element. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → C(Fin r → ℝ, PSL2))
  (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)

local notation "X" => (Fin r → ℝ)
local notation "Q[" t "]" => (fun c => q c t)
local notation "J[" t "]" => ((F.physicalRetwist t).nativeAlgebra Q[t])
local notation "E[" t "]" => (F.continuousRetwistGeneratedEquiv q root hPaths t)
local notation "L" => (F.continuousRetwistAlgebra q)

/-- The fixed original word marking between any two real twist values. -/
def continuousRetwistBetween (s t : X) : generated J[s] ≃* generated J[t] :=
  E[s].symm.trans E[t]

/-- The original directed seam itself is transported, with its full,
unreduced physical twist parameter. -/
theorem continuousRetwistBetween_seam (s t : X) (e : Fin r × Fin 2) :
    F.continuousRetwistBetween q root hPaths s t (seamInGenerated (A := J[s]) e) =
      seamInGenerated (A := J[t]) e := by
  let a := seamInGenerated (A := L) e
  have he (u : X) : E[u] a = seamInGenerated (A := J[u]) e := by
    apply Subtype.ext
    rw [continuousRetwistGeneratedEquiv_apply]
    obtain ⟨i,j⟩ := e
    fin_cases j <;> rfl
  unfold continuousRetwistBetween
  rw [← he s,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,he t]

/-- The fixed vertex action is the original group, conjugated by its
actual placement at the new parameter. -/
theorem continuousRetwistBetween_vertex (s t : X) (c : Fin D.components)
    (a : (ρ c).val.hom.range) :
    let bₛ : (J[s]).group c := ⟨q c s * a.val * (q c s)⁻¹,⟨a.val,a.property,rfl⟩⟩
    let bₜ : (J[t]).group c := ⟨q c t * a.val * (q c t)⁻¹,⟨a.val,a.property,rfl⟩⟩
    F.continuousRetwistBetween q root hPaths s t (vertexInGenerated (A := J[s]) c bₛ) =
      vertexInGenerated (A := J[t]) c bₜ := by
  let b : C(Fin r → ℝ,PSL2) :=
    ⟨fun u => q c u * a.val * (q c u)⁻¹,
      ((q c).continuous.mul continuous_const).mul (q c).continuous.inv⟩
  let d := vertexInGenerated (A := L) c ⟨b,⟨a,rfl⟩⟩
  have he (u : X) :
      E[u] d = vertexInGenerated (A := J[u]) c
        ⟨q c u * a.val * (q c u)⁻¹,⟨a.val,a.property,rfl⟩⟩ :=
    Subtype.ext rfl
  dsimp only
  unfold continuousRetwistBetween
  rw [← he s,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,he t]

#print axioms continuousRetwistBetween_seam
#print axioms continuousRetwistBetween_vertex

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
