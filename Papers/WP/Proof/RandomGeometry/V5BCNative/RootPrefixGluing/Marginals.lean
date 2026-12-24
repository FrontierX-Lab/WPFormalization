import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGluing.PairKernel

/-! Exact small finite first law and INDEPENDENT infinite-root/full-Source
product law of the actual joined kernel. No independence result is a field. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGluing
open Common VertexRoot StarFactor ResidualChildPrefixKernel WholePrefixCoupling
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable (G : Kernel CompleteWithCemetery (MarkedCemetery × Spine halfType.val))

def firstKernel : Kernel CompleteWithCemetery SmallFinite := Kernel.id ×ₖ G.map Prod.fst

lemma joinedKernel_first [IsMarkovKernel G] :
    (joinedKernel G).map Prod.fst=(firstKernel G).comap Prod.fst measurable_fst := by
  apply Kernel.ext
  intro p
  ext A hA
  rw [Kernel.map_apply' _ measurable_fst _ hA,joinedKernel_eq_map,
    Measure.map_apply (measurable_const.prodMk measurable_fst |>.prodMk
      (measurable_const.prodMk measurable_snd)) (measurable_fst hA),
    Kernel.comap_apply,firstKernel]
  let := Kernel.IsMarkovKernel.map G measurable_fst
  rw [Kernel.id_prod_apply' _ p.1 hA,Kernel.map_apply' _ measurable_fst _
    (measurable_prodMk_left hA)]
  rfl

lemma joinedMeasure_first [IsMarkovKernel G] (R : Measure RootPair) :
    (joinedMeasure G R).map Prod.fst=firstKernel G ∘ₘ (R.map Prod.fst) := by
  rw [joinedMeasure,Measure.map_comp _ _ measurable_fst,joinedKernel_first,
    kernel_comap_comp_map _ _ Prod.fst measurable_fst]

def productSourceKernel (S : ClassicalSpineSource halfType) :
    Kernel CompleteWithCemetery InfiniteRootSource := Kernel.id ×ₖ Kernel.const _ S.probability

lemma productSourceKernel_eq_map (S : ClassicalSpineSource halfType) (q : CompleteWithCemetery) :
    productSourceKernel S q=S.probability.map (Prod.mk q) := by
  let := S.isProbability
  ext A hA
  rw [productSourceKernel,Kernel.id_prod_apply' _ q hA,Kernel.const_apply,
    Measure.map_apply (f := Prod.mk q) (measurable_const.prodMk measurable_id) hA]

lemma productSourceKernel_comp (S : ClassicalSpineSource halfType) (ν : Measure CompleteWithCemetery) :
    productSourceKernel S ∘ₘ ν=ν.prod S.probability := by
  have he : (productSourceKernel S : CompleteWithCemetery → Measure InfiniteRootSource)=
      fun q => S.probability.map (Prod.mk q) :=
    funext (productSourceKernel_eq_map S)
  rw [he,Measure.prod]

lemma joinedKernel_second [IsMarkovKernel G] (S : ClassicalSpineSource halfType)
    (hs : ∀ q : CompleteWithCemetery, (G q).map Prod.snd=S.probability) :
    (joinedKernel G).map Prod.snd=(productSourceKernel S).comap Prod.snd measurable_snd := by
  apply Kernel.ext
  intro p
  have hm : Measurable (fun q : MarkedCemetery × Spine halfType.val =>
      ((p.1,q.1),(p.2,q.2))) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  rw [Kernel.map_apply _ measurable_snd,joinedKernel_eq_map,
    Measure.map_map measurable_snd hm,Kernel.comap_apply,productSourceKernel_eq_map,
    ←hs p.1,Measure.map_map (g := Prod.mk p.2)
      (measurable_const.prodMk measurable_id) measurable_snd]
  rfl

/-- The infinite root and the full Source are independent by the genuine
constant second marginal of the constructed conditional coupling. -/
lemma joinedMeasure_second [IsMarkovKernel G] (S : ClassicalSpineSource halfType)
    (hs : ∀ q : CompleteWithCemetery, (G q).map Prod.snd=S.probability)
    (R : Measure RootPair) :
    (joinedMeasure G R).map Prod.snd=(R.map Prod.snd).prod S.probability := by
  rw [joinedMeasure,Measure.map_comp _ _ measurable_snd,joinedKernel_second G S hs,
    kernel_comap_comp_map _ _ Prod.snd measurable_snd,productSourceKernel_comp]

end WP.V5.Brownian.BC.RootPrefixGluing
