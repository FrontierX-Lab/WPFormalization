import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousRetwistMarkedGenerators

/-! The same prescribed graph monodromy transports every actual
parabolic conjugacy class and its named cusp generator. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Local.CutTree GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → C(Fin r → ℝ,PSL2))

local notation "X" => (Fin r → ℝ)
local notation "qAt[" s "]" => (fun c => q c s)
local notation "F[" s "]" => (F.physicalRetwist s)
local notation "J[" s "]" => ((F[s]).nativeAlgebra qAt[s])

/-- The exact native marked graph retwist sends original cusp words to the
same named primitive words and preserves all actual parabolic elements. -/
theorem actual_prescribed_chamber_retwist_parabolics
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)
    (s t : X) (Γ Λ : SurfaceGroup) (P : PeripheralSystem Γ n) (Q : PeripheralSystem Λ n)
    (hΓ : Deck Γ = generated J[s]) (hΛ : Deck Λ = generated J[t])
    (hP : ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) qAt[s] j)
    (hQ : ∀ j, (Q.generator j : PSL2) = placedCuspDeck (ρ := ρ) qAt[t] j) :
    let E := (MulEquiv.subgroupCongr hΓ).trans
      ((F.continuousRetwistBetween q root hPaths s t).trans (MulEquiv.subgroupCongr hΛ.symm))
    (∀ j, E (P.generator j) = Q.generator j) ∧
      ∀ d : Deck Γ, IsParabolicPSL (d : PSL2) ↔ IsParabolicPSL (E d : PSL2) := by
  dsimp only
  let E := (MulEquiv.subgroupCongr hΓ).trans
    ((F.continuousRetwistBetween q root hPaths s t).trans (MulEquiv.subgroupCongr hΛ.symm))
  let e (u : X) := F.continuousRetwistGeneratedEquiv q root hPaths u
  have hEval (u : X) (j : Fin n) :
      (e u (F.continuousRetwistCusp q j)).val = placedCuspDeck (ρ := ρ) qAt[u] j :=
    (F.continuousRetwistGeneratedEquiv_apply q root hPaths u (F.continuousRetwistCusp q j)).trans
      (F.continuousRetwistCusp_apply q j u)
  have hGen (j : Fin n) : E (P.generator j) = Q.generator j := by
    let b := (MulEquiv.subgroupCongr hΓ) (P.generator j)
    have hB : b = e s (F.continuousRetwistCusp q j) := Subtype.ext ((hP j).trans (hEval s j).symm)
    apply Subtype.ext
    change (F.continuousRetwistBetween q root hPaths s t b).val = (Q.generator j : PSL2)
    rw [hB]
    change (e t ((e s).symm (e s (F.continuousRetwistCusp q j)))).val = (Q.generator j : PSL2)
    rw [MulEquiv.symm_apply_apply,hEval,hQ]
  refine ⟨hGen,fun d => ?_⟩
  rw [P.complete d,Q.complete (E d)]
  constructor
  · rintro ⟨j,b,z,hz,hd⟩
    exact ⟨j,E b,z,hz,by rw [hd,map_mul,map_mul,map_zpow,map_inv,hGen]⟩
  · rintro ⟨j,b,z,hz,hd⟩
    refine ⟨j,E.symm b,z,hz,?_⟩
    apply E.injective
    rwa [map_mul,map_mul,map_inv,map_zpow,MulEquiv.apply_symm_apply,hGen]

#print axioms actual_prescribed_chamber_retwist_parabolics

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
