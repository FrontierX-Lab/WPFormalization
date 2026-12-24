import Papers.WP.Proof.Local.ActualStarOrbitalValues.Source
import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Cap
import Papers.WP.Proof.Critical.TrueCutExpectation.Catalogue

/-! Actual physical AH roots classified by the finite NUMERICAL descriptor
catalogue only. No old orbitMem or geometry of arbitrary weak T is inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OrbitalCatalogueWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.RootedWindows
open WP.V5.StarOrbitalValues WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- Every actual ordered root occurs in exactly one numerical descriptor
class. This equality is independent of WP integration or any source family. -/
theorem ordered_root_tsum_eq_catalogue_shapes
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n r:ℕ}
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (W:ℝ) (f:ℝ→ℝ) (T:ℝ) (X:G.Moduli g n (fun _=>0)) :
    (∑'a:OrderedRoot (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) r W,
      ENNReal.ofReal (let Q:=piece (A.model g n X) (hcA g n X) (chosenSourceLift (A.model g n X).surface) (beta X) a.1 a.2.val;
        ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
          ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
            Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
              Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2)))=
      ∑o:Top.Orbit g n r,actualStarShapeSum A hcA (Top.cut o) W beta f T X :=by
  rw [ENNReal.tsum_sigma']
  unfold actualStarShapeSum
  conv_rhs=>rw [←tsum_fintype (L:=SummationFilter.unconditional _),ENNReal.tsum_comm]
  apply tsum_congr
  intro sigma
  conv_rhs=>rw [tsum_fintype]
  obtain ⟨o,ho,huniq⟩:=WP.V5.Stage1.TrueCutExpectation.exists_unique_catalogue
    A Top hcA X (beta X) sigma
  rw [Finset.sum_eq_single o]
  · rw [ite_eq_left ho,tsum_fintype]
    exact (Finset.sum_subtype (p:=fun c=>∀e:Fin r,∃b:Fin 2,
      (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma).edgeVertex (e,b)=c)
      (Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,
      (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma).edgeVertex (e,b)=c))
      (by intro c;simp only [Finset.mem_filter,Finset.mem_univ,true_and])
      (fun c=>ENNReal.ofReal (let Q:=piece (A.model g n X) (hcA g n X) (chosenSourceLift (A.model g n X).surface) (beta X) sigma c;
        ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
          ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
            Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
              Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2)))).symm
  · intro p _hp hpo
    exact ite_eq_right (fun hp=>hpo (huniq p hp))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ o))

/-- Original ambient nonsimple AH equals the exact finite numerical cut
catalogue formula. ALL positive repetitions, r=0 and edge r! are retained;
the cutoff comes from the already-proved actual filling-area argument. -/
theorem original_nonsimple_eq_finite_catalogue_shapes
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (f:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) (X:G.Moduli g n (fun _=>0)) :
    ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)=
      ∑r∈Finset.range (⌊2*T/Real.pi⌋₊+3),(r.factorial:ℝ≥0∞)⁻¹*
        ∑o:Top.Orbit g n r,actualStarShapeSum A hcA (Top.cut o) (2*T) beta f T X :=by
  rw [WP.V5.OrbitalOrderedNN.original_nonsimple_eq_finite_ordered_roots W0
    (A.model g n X) (hcA g n X) (SB.regularity g n hg X)
    (chosenSourceLift (A.model g n X).surface) (beta X) f T hf]
  apply Finset.sum_congr rfl
  intro r _hr
  rw [ordered_root_tsum_eq_catalogue_shapes A hcA Top beta (2*T) f T X]

end WP.V5.OrbitalCatalogueWP
