import Papers.WP.Proof.Local.TwoRootKernelLimit.RankCatalogue
import Papers.WP.Proof.Local.GlobalDisjointPairWP.SourceLabels

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelLimit
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

open WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.PairSourceWeight WP.V5.CutEdgeReindex
include hF in
/-- The ORIGINAL actual source disjoint-pair observable is bounded by ONE
finite family of actual independent kernels. Original r!/source-index
normalization is consumed exactly once, before the finite type fold. -/
theorem original_disjoint_pair_integral_le_canonical_kernels
    (T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hs : WP.Stable g n)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (hLarge : 2*(DisjointSourceWindow.pairRootCap R S j k+2)<g) :
    Measurable (originalDisjointPairSum (SB:=SB) A hcA hs R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a))) ∧
    (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA hs R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂G.wpMeasure g n (fun _=>0))≤
      ∑k1∈Finset.range (DisjointSourceWindow.pairRootCap R S j k+3),
        ∑k2∈Finset.range (DisjointSourceWindow.pairRootCap R S j k+3),
          ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
            ∑p : SlotPattern (k1+k2),
              ∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
                (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
                  admissiblePositiveKernel F g (DisjointSourceWindow.pairRootCap R S j k) p a
                    (Equiv.refl _) x R S hR hS j k hj hk f q)*∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict
                    (physicalBox (Fintype.card (SlotPattern.Edge p))
                      (DisjointSourceWindow.pairCurveWindow R S j k)):=by
  have hg : 4<g:=by omega
  have h11 : (g,n)≠(1,1):=by intro he; have hh := congrArg Prod.fst he; change g=1 at hh; omega
  have h20 : (g,n)≠(2,0):=by intro he; have hh := congrArg Prod.fst he; change g=2 at hh; omega
  obtain ⟨hm,he⟩:=original_disjoint_pair_wp_formula_source_labels A T hcA hs W0 S0 h11 h20
    R S hR hS j k _ (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
      _ (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
  refine ⟨hm,he.trans_le ?_⟩
  simpa only [MulticurveTopology.coefficient,physicalBox] using
    original_catalogue_rank_sum_le_canonical_kernels W0 S0 F hF T g n
      (DisjointSourceWindow.pairRootCap R S j k) hLarge
        (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q

end WP.V5.Stage1.PairKernelLimit
