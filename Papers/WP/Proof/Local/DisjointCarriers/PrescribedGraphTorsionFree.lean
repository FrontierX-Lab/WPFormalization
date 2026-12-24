import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGeometry
import Papers.WP.Proof.Local.DisjointCarriers.GraphSeamTorsionFree

/-! Torsion-freeness of the very same graph of placed original pieces. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreCover
open WP.V5.GenuineChildCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

/-- The shortest-word proof applies to the original generated graph
group with the same placements and identity tree routes. -/
theorem native_torsionFree
    (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (root : Fin D.components) : TorsionFree (GraphSeam.generated (F.nativeAlgebra q)) := by
  refine GraphSeam.torsionFree_generated (F.nativeAlgebra q) (F.nativeGeometry q) hPaths ?_ ?_ ?_ root
  · rintro ⟨e,j⟩
    change (e,j.rev) ≠ (e,j)
    fin_cases j <;> simp
  · intro a
    exact (ρ a).property.core_interior_nonempty.image _
  · intro a
    let T := (ρ a).val.hom.range
    let M := MulAut.conj (q a)
    let e := T.equivMapOfInjective M.toMonoidHom M.injective
    intro g n hn hp
    apply e.symm.injective
    have hp' : e.symm g ^ n = 1 := by rw [← map_pow, hp, map_one]
    simpa only [map_one] using (ρ a).property.torsionFree (e.symm g) n hn hp'

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
