import Papers.WP.Proof.Geometry.HausdorffFiniteSheets.HausdorffSheets
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.MetricSpace.Polish

noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory Topology
namespace WP.V5.Stage1.SheetLength

local instance sigmaMetric {ι:Type u} {E:ι → Type v} [∀i,MetricSpace (E i)] :
    MetricSpace (Σi,E i):=Metric.Sigma.metricSpace
local instance sigmaMeasurable {ι:Type u} {E:ι → Type v} [∀i,MetricSpace (E i)] :
    MeasurableSpace (Σi,E i):=borel (Σi,E i)
local instance sigmaBorel {ι:Type u} {E:ι → Type v} [∀i,MetricSpace (E i)] :
    BorelSpace (Σi,E i):=⟨rfl⟩

/-- The disjoint union metric retains the actual metric of EVERY sheet;
its H1 measure is a sum, so coincident images keep their multiplicity. -/
theorem sigma_hausdorff_one_eq_tsum
    {ι:Type u} {E:ι → Type v} [Countable ι] [∀i,MetricSpace (E i)]
    [∀i,MeasurableSpace (E i)] [∀i,BorelSpace (E i)]
    [∀i,SecondCountableTopology (E i)]
    (S:Set (Σi,E i)) (hS:MeasurableSet[borel (Σi,E i)] S) :
    (Measure.hausdorffMeasure 1:Measure (Σi,E i)) S=
      ∑' i,(Measure.hausdorffMeasure 1:Measure (E i)) (Sigma.mk i ⁻¹' S):=by
  let T (i:ι):Set (Σi,E i):=Sigma.mk i '' (Sigma.mk i ⁻¹' S)
  have ht (i:ι):MeasurableSet (T i):=
    IsOpenEmbedding.sigmaMk.measurableEmbedding.measurableSet_image.mpr
      (hS.preimage continuous_sigmaMk.measurable)
  have hd:Pairwise (fun i j=>Disjoint (T i) (T j)):=by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a,ha,hax⟩ ⟨b,hb,hbx⟩
    exact hij (congrArg Sigma.fst (hax.trans hbx.symm))
  have hu:(⋃i,T i)=S:=by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      obtain ⟨a,ha,rfl⟩:=hi
      exact ha
    · rintro hx
      exact mem_iUnion.mpr ⟨x.1,x.2,hx,rfl⟩
  calc
    _=(Measure.hausdorffMeasure 1:Measure (Σi,E i)) (⋃i,T i):=congrArg _ hu.symm
    _=∑'i,(Measure.hausdorffMeasure 1:Measure (Σi,E i)) (T i):=measure_iUnion hd ht
    _=_:=tsum_congr (fun i=>(Metric.Sigma.isometry_mk (E:=E) i).hausdorffMeasure_image
      (Or.inl (by norm_num : (0:ℝ)≤1)) _)

/-- A countable labelled family of true local isometries is bounded by
TWICE the target H1 when the actual labelled source fibres have size<=2.
The estimate is a SUM of sheet measures, never a union of their images. -/
theorem tsum_hausdorff_one_preimage_le_twice
    {ι:Type u} {E:ι → Type v} {X:Type w} [Countable ι]
    [∀i,MetricSpace (E i)] [∀i,PolishSpace (E i)]
    [∀i,MeasurableSpace (E i)] [∀i,BorelSpace (E i)]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f:∀i,E i → X) (hf:∀i,Continuous (f i))
    (hlocal:∀i x,∃U:Set (E i),IsOpen U ∧ x∈U ∧ Isometry (fun y:U=>f i y.val))
    (T:Set X) (hT:MeasurableSet T)
    (htwo:∀a b c:(Σi,E i),f a.1 a.2∈T →
      f a.1 a.2=f b.1 b.2 → f a.1 a.2=f c.1 c.2 → a=b ∨ a=c ∨ b=c) :
    (∑'i,(Measure.hausdorffMeasure 1:Measure (E i)) (f i ⁻¹' T))≤
      2*(Measure.hausdorffMeasure 1:Measure X) T:=by
  let F:(Σi,E i) → X:=fun a=>f a.1 a.2
  have hF:Continuous F:=continuous_sigma hf
  have hloc:∀x,∃U:Set (Σi,E i),IsOpen U ∧ x∈U ∧ Isometry (fun y:U=>F y.val):=by
    rintro ⟨i,x⟩
    obtain ⟨U,hU,hx,hi⟩:=hlocal i x
    refine ⟨Sigma.mk i '' U,IsOpenEmbedding.sigmaMk.isOpenMap _ hU,⟨x,hx,rfl⟩,Isometry.of_dist_eq ?_⟩
    intro a b
    obtain ⟨a',ha,hea⟩:=a.property
    obtain ⟨b',hb,heb⟩:=b.property
    have h:=hi.dist_eq ⟨a',ha⟩ ⟨b',hb⟩
    change dist (F a.val) (F b.val)=dist a.val b.val
    rw [←hea,←heb]
    exact h.trans ((Metric.Sigma.isometry_mk (E:=E) i).dist_eq a' b').symm
  have hS:MeasurableSet (F ⁻¹' T):=hT.preimage hF.measurable
  change (∑'i,(Measure.hausdorffMeasure 1:Measure (E i)) (Sigma.mk i ⁻¹' (F ⁻¹' T)))≤_
  rw [←sigma_hausdorff_one_eq_tsum (F ⁻¹' T) hS]
  calc
    _≤2*(Measure.hausdorffMeasure 1:Measure X) (F '' (F ⁻¹' T)):=by
      apply FiniteSheetMeasure.hausdorff_one_le_twice_image_of_local_isometry F hF hloc hS
      intro a ha b _hb c _hc hab hac
      exact htwo a b c ha hab hac
    _≤_:=by
      gcongr
      exact image_preimage_subset F T

end WP.V5.Stage1.SheetLength
