import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGluing.Carrier

/-! Retain BOTH original roots while applying the genuine child-prefix
kernel at the finite root. All resulting fields are literal coordinates. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGluing
open Common VertexRoot StarFactor ResidualChildPrefixKernel
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable (G : Kernel CompleteWithCemetery (MarkedCemetery × Spine halfType.val))

def joinedKernel : Kernel RootPair SmallJoined :=
  (Kernel.id ×ₖ G.comap Prod.fst measurable_fst).map shuffle

instance joinedKernel_markov [IsMarkovKernel G] : IsMarkovKernel (joinedKernel G) := by
  unfold joinedKernel
  exact Kernel.IsMarkovKernel.map _ measurable_shuffle

def joinedMeasure (R : Measure RootPair) : Measure SmallJoined := joinedKernel G ∘ₘ R

lemma joinedKernel_eq_map [IsMarkovKernel G] (p : RootPair) :
    joinedKernel G p=(G p.1).map (fun q => ((p.1,q.1),(p.2,q.2))) := by
  ext A hA
  rw [joinedKernel,Kernel.map_apply' _ measurable_shuffle _ hA,
    Kernel.id_prod_apply' _ p (measurable_shuffle hA),
    Kernel.comap_apply,Measure.map_apply (measurable_const.prodMk measurable_fst |>.prodMk
      (measurable_const.prodMk measurable_snd)) hA]
  rfl

instance joinedMeasure_probability [IsMarkovKernel G] (R : Measure RootPair) [IsProbabilityMeasure R] :
    IsProbabilityMeasure (joinedMeasure G R) := by unfold joinedMeasure;infer_instance

end WP.V5.Brownian.BC.RootPrefixGluing
