import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.BallMetric
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
set_option autoImplicit false
universe u
open Set MeasureTheory Topology
open scoped ENNReal UpperHalfPlane
namespace WP.V5.Stage1.HyperbolicH1

/-- Countable disjoint refinement globalizes genuine local measure
inequalities. No local/global preservation law is put into source data. -/
theorem measure_apply_le_of_locally_le
    {X:Type u} [TopologicalSpace X] [LindelofSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (mu nu:Measure X) (K:ℝ≥0∞)
    (hlocal:∀x:X,∃U:Set X,IsOpen U ∧ x∈U ∧
      ∀A⊆U,MeasurableSet A → nu A≤K*mu A)
    (S:Set X) (hS:MeasurableSet S):nu S≤K*mu S:=by
  classical
  by_cases hX:Nonempty X
  · let _ :Nonempty X:=hX
    choose U hU hx hbound using hlocal
    obtain ⟨c,hc⟩:=isLindelof_univ.indexed_countable_subcover U hU (by
      intro x _
      exact mem_iUnion.mpr ⟨x,hx x⟩)
    let D:ℕ → Set X:=fun n=>S∩disjointed (fun k=>U (c k)) n
    have hm (n:ℕ):MeasurableSet (D n):=
      hS.inter (MeasurableSet.disjointed (fun k=>(hU (c k)).measurableSet) n)
    have hd:Pairwise (fun i j=>Disjoint (D i) (D j)):=
      pairwise_disjoint_mono (disjoint_disjointed _) (fun _=>inter_subset_right)
    have hu:(⋃n,D n)=S:=by
      simp only [D,←inter_iUnion,iUnion_disjointed,univ_subset_iff.mp hc,inter_univ]
    calc
      nu S=∑'n,nu (D n):=by rw [←measure_iUnion hd hm,hu]
      _≤∑'n,K*mu (D n):=ENNReal.tsum_le_tsum (fun n=>
        hbound (c n) (D n) (inter_subset_right.trans (disjointed_subset _ _)) (hm n))
      _=K*∑'n,mu (D n):=ENNReal.tsum_mul_left
      _=K*mu S:=by rw [←measure_iUnion hd hm,hu]
  · let _ :IsEmpty X:=⟨fun x=>hX ⟨x⟩⟩
    have he:S=∅:=by ext x;exact isEmptyElim x
    simp only [he,measure_empty,mul_zero,le_refl]

/-- Euclidean H1 pulled back by the ACTUAL upper-half-plane coordinate
embedding, with its original Borel sigma algebra. -/
def coordinateH1:Measure ℍ:=(Measure.hausdorffMeasure 1:Measure ℂ).comap UpperHalfPlane.coe

/-- The genuine reciprocal-height density, not a substituted perimeter. -/
def weightedCoordinateH1:Measure ℍ:=coordinateH1.withDensity (fun z:ℍ=>ENNReal.ofReal (1/z.im))

theorem coordinateH1_apply (S:Set ℍ):coordinateH1 S=
    (Measure.hausdorffMeasure 1:Measure ℂ) (UpperHalfPlane.coe '' S):=
  UpperHalfPlane.measurableEmbedding_coe.comap_apply _ S

theorem weightedCoordinateH1_apply (S:Set ℍ) (hS:MeasurableSet S):
    weightedCoordinateH1 S=∫⁻z in S,ENNReal.ofReal (1/z.im) ∂coordinateH1:=
  withDensity_apply _ hS

end WP.V5.Stage1.HyperbolicH1
