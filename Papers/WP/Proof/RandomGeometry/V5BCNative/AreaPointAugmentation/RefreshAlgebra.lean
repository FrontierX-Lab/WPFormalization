import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.PointMeasurable

/-! Short measure algebra for the actual independent triangle-point
refresh. All maps and kernels carry their Borel proofs; no fallback map
convention, conditional result or arbitrary probability model is used. -/
noncomputable section
namespace WP.V5.Brownian.BC.AreaPointAugmentation
open MeasureTheory Set Filter

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

lemma bind_after_map (μ : Measure A) (f : A → B) (κ : B → Measure C)
    (hf : Measurable f) (hκ : Measurable κ) :
    (μ.map f).bind κ = μ.bind (fun a => κ (f a)) := by
  rw [Measure.bind, Measure.map_map hκ hf]
  rfl

lemma map_after_bind (μ : Measure A) (κ : A → Measure B) (f : B → C)
    (hκ : Measurable κ) (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun a => (κ a).map f) := by
  rw [Measure.bind, ← Measure.join_map_map hf,
    Measure.map_map (Measure.measurable_map f hf) hκ]
  rfl

/-- Refresh the second coordinate by the SAME independent probability law.
This is valid for any original first-coordinate measure. -/
lemma actual_product_point_refresh (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure ν] :
    (μ.prod ν).bind (fun p : A × B => ν.map (Prod.mk p.1)) = μ.prod ν := by
  have hleft : Measurable (fun a : A => ν.map (Prod.mk a)) := Measurable.map_prodMk_left
  have hrefresh : Measurable (fun p : A × B => ν.map (Prod.mk p.1)) :=
    hleft.comp measurable_fst
  have hi (a : A) :
      (ν.map (Prod.mk a)).bind (fun p : A × B => ν.map (Prod.mk p.1)) =
        ν.map (Prod.mk a) := by
    rw [bind_after_map ν (Prod.mk a) _ (measurable_const.prodMk measurable_id) hrefresh]
    change ν.bind (fun _ => ν.map (Prod.mk a)) = _
    rw [Measure.bind_const,measure_univ,one_smul]
  simp only [Measure.prod]
  rw [Measure.bind_bind hleft.aemeasurable hrefresh.aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall hi)

lemma actual_mapped_product_point_refresh (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure ν] (g : A × B → C) (hg : Measurable g)
    (κ : C → Measure C) (hκ : Measurable κ)
    (he : ∀ a b, κ (g (a,b)) = (ν.map (Prod.mk a)).map g) :
    ((μ.prod ν).map g).bind κ = (μ.prod ν).map g := by
  rw [bind_after_map _ g κ hg hκ]
  have hm : Measurable (fun p : A × B => ν.map (Prod.mk p.1)) :=
    Measurable.map_prodMk_left.comp measurable_fst
  calc
    (μ.prod ν).bind (fun p => κ (g p)) =
        (μ.prod ν).bind (fun p => (ν.map (Prod.mk p.1)).map g) :=
      Measure.bind_congr_right (Eventually.of_forall (fun p => he p.1 p.2))
    _ = ((μ.prod ν).bind (fun p => ν.map (Prod.mk p.1))).map g :=
      (map_after_bind _ _ g hm hg).symm
    _ = (μ.prod ν).map g := congrArg (fun m : Measure (A × B) => m.map g)
      (actual_product_point_refresh μ ν)

lemma measurable_map_sections (ν : Measure B) [SFinite ν] (g : A × B → C)
    (hg : Measurable g) : Measurable (fun a => ν.map (fun b => g (a,b))) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hm := measurable_measure_prodMk_left (ν := ν) (hg hS)
  convert hm using 1
  funext a
  exact Measure.map_apply (hg.comp (measurable_const.prodMk measurable_id)) hS

/-- Literal exchange of the independent second and third factors. -/
lemma actual_triple_exchange (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    ((μ.prod ν).prod ρ).map (fun p => ((p.1.1,p.2),p.1.2)) = (μ.prod ρ).prod ν := by
  let e₁ : (A × B) × C ≃ᵐ A × B × C := MeasurableEquiv.prodAssoc
  let e₂ : A × C × B ≃ᵐ (A × C) × B := MeasurableEquiv.prodAssoc.symm
  have hswap : ((μ.prod (ν.prod ρ)).map (Prod.map id Prod.swap)) = μ.prod (ρ.prod ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap,Measure.map_id,
      Measure.prod_swap]
  have hend : (μ.prod (ρ.prod ν)).map e₂=(μ.prod ρ).prod ν := by
    have h := congrArg (fun m : Measure (A × C × B) => m.map e₂)
      (Measure.prodAssoc_prod (μ := μ) (ν := ρ) (τ := ν))
    simpa only [e₂,MeasurableEquiv.map_symm_map] using h.symm
  calc
    ((μ.prod ν).prod ρ).map (fun p => ((p.1.1,p.2),p.1.2)) =
        ((((μ.prod ν).prod ρ).map e₁).map (Prod.map id Prod.swap)).map e₂ := by
      rw [Measure.map_map e₂.measurable (measurable_id.prodMap measurable_swap),
        Measure.map_map (e₂.measurable.comp (measurable_id.prodMap measurable_swap)) e₁.measurable]
      rfl
    _ = (μ.prod ρ).prod ν := by
      rw [show ((μ.prod ν).prod ρ).map e₁=μ.prod (ν.prod ρ) from Measure.prodAssoc_prod,
        hswap,hend]

/-- Restricting on a recorded event which the literal refresh preserves
commutes with that refresh. In particular this applies to true forest size. -/
lemma actual_refresh_restrict (μ : Measure A) (ν : Measure B) [SFinite ν]
    (u : A × B → A) (hu : Measurable u) (s : Set A) (hs : MeasurableSet s)
    (hp : ∀ a b, u (a,b) ∈ s ↔ a ∈ s) :
    (μ.restrict s).bind (fun a => ν.map (fun b => u (a,b))) =
      (μ.bind (fun a => ν.map (fun b => u (a,b)))).restrict s := by
  have hk := measurable_map_sections ν u hu
  ext E hE
  rw [Measure.bind_apply hE hk.aemeasurable,Measure.restrict_apply hE,
    Measure.bind_apply (hE.inter hs) hk.aemeasurable,← lintegral_indicator hs]
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro a
  change s.indicator (fun a => (ν.map (fun b => u (a,b))) E) a =
    (ν.map (fun b => u (a,b))) (E ∩ s)
  rw [Measure.map_apply (f := fun b => u (a,b))
    (hu.comp (measurable_const.prodMk measurable_id)) (hE.inter hs)]
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha,Measure.map_apply
      (f := fun b => u (a,b)) (hu.comp (measurable_const.prodMk measurable_id)) hE]
    congr 1
    ext b
    exact (and_iff_left ((hp a b).mpr ha)).symm
  · rw [Set.indicator_of_notMem ha]
    have he : (fun b => u (a,b)) ⁻¹' (E ∩ s)=∅ := by
      ext b
      simp only [Set.mem_preimage,Set.mem_inter_iff,Set.mem_empty_iff_false,iff_false,not_and]
      intro _ hm
      exact ha ((hp a b).mp hm)
    rw [he,measure_empty]

lemma product_map_as_bind (μ : Measure A) (ν : Measure B) [SFinite ν]
    (g : A × B → C) (hg : Measurable g) :
    (μ.prod ν).map g=μ.bind (fun a => ν.map (fun b => g (a,b))) := by
  rw [Measure.prod,map_after_bind _ _ g Measurable.map_prodMk_left hg]
  apply Measure.bind_congr_right
  apply Eventually.of_forall
  intro a
  exact Measure.map_map (f := Prod.mk a) hg (measurable_const.prodMk measurable_id)

end WP.V5.Brownian.BC.AreaPointAugmentation
