import Papers.WP.Proof.Geometry.ActualStockWeakSimilarity.Area

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace WP.V5.Spectral.StockWeakSimilarity
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.CuspPointH1
open Set MeasureTheory
open scoped ENNReal _root_.Topology

def transportX (a:ℂ) (ha:a≠0) (gx gy:Plane→ℂ) (p:Plane) : ℂ :=
  ((similarity a ha).symm (1,0)).1 • gx ((similarity a ha).symm p)+
    ((similarity a ha).symm (1,0)).2 • gy ((similarity a ha).symm p)

def transportY (a:ℂ) (ha:a≠0) (gx gy:Plane→ℂ) (p:Plane) : ℂ :=
  ((similarity a ha).symm (0,1)).1 • gx ((similarity a ha).symm p)+
    ((similarity a ha).symm (0,1)).2 • gy ((similarity a ha).symm p)

lemma transported_memLp (a:ℂ) (ha:a≠0) (f:Plane→ℂ)
    (hf:MemLp f 2 (volume.restrict unitDisk)) :
    MemLp (f ∘ (similarity a ha).symm) 2 (volume.restrict (stockDomain a)) := by
  have hEmb : MeasurableEmbedding (similarity a ha:Plane→Plane) :=
    (similarity a ha).toHomeomorph.measurableEmbedding
  rw [←(similarity_measurePreserving a ha).map_eq]
  apply hEmb.memLp_map_measure_iff.mpr
  have h := hf.smul_measure (show ENNReal.ofReal (‖a‖^2)≠⊤ from ENNReal.ofReal_ne_top)
  rw [Function.comp_assoc,(similarity a ha).symm_comp_self,Function.comp_id]
  exact h

lemma transported_gradient_memLp (a:ℂ) (ha:a≠0) (gx gy:Plane→ℂ)
    (hx:MemLp gx 2 (volume.restrict unitDisk)) (hy:MemLp gy 2 (volume.restrict unitDisk)) :
    MemLp (transportX a ha gx gy) 2 (volume.restrict (stockDomain a)) ∧
      MemLp (transportY a ha gx gy) 2 (volume.restrict (stockDomain a)) := by
  have hX := transported_memLp a ha gx hx
  have hY := transported_memLp a ha gy hy
  exact ⟨(hX.const_smul (((similarity a ha).symm (1,0)).1)).add
      (hY.const_smul (((similarity a ha).symm (1,0)).2)),
    (hX.const_smul (((similarity a ha).symm (0,1)).1)).add
      (hY.const_smul (((similarity a ha).symm (0,1)).2))⟩

/-- No derivative is discarded at the center: invertible linear change
commutes with the actual totalized Frechet derivative at EVERY point,
even before differentiability is known. -/
lemma plane_linear_decompose (A:Plane→L[ℝ]ℂ) (v:Plane) :
    A v=v.1 • A (1,0)+v.2 • A (0,1) := by
  have hv : v=v.1 • (1,0)+v.2 • (0,1) := by ext <;> simp
  calc
    _ = A (v.1 • (1,0)+v.2 • (0,1)) := congrArg A hv
    _ = _ := by rw [map_add,map_smul,map_smul]

lemma transported_actual_derivatives (a:ℂ) (ha:a≠0) (f:Plane→ℂ) (p:Plane) :
    fderiv ℝ (f ∘ (similarity a ha).symm) p (1,0) =
      transportX a ha (fun q=>fderiv ℝ f q (1,0)) (fun q=>fderiv ℝ f q (0,1)) p ∧
    fderiv ℝ (f ∘ (similarity a ha).symm) p (0,1) =
      transportY a ha (fun q=>fderiv ℝ f q (1,0)) (fun q=>fderiv ℝ f q (0,1)) p := by
  rw [(similarity a ha).symm.comp_right_fderiv]
  constructor
  · change fderiv ℝ f ((similarity a ha).symm p) ((similarity a ha).symm (1,0))=_
    exact plane_linear_decompose (fderiv ℝ f ((similarity a ha).symm p)) ((similarity a ha).symm (1,0))
  · change fderiv ℝ f ((similarity a ha).symm p) ((similarity a ha).symm (0,1))=_
    exact plane_linear_decompose (fderiv ℝ f ((similarity a ha).symm p)) ((similarity a ha).symm (0,1))

theorem actual_similarity_h1 (a:ℂ) (ha:a≠0) (f gx gy:Plane→ℂ)
    (hf:MemLp f 2 (volume.restrict unitDisk))
    (hx:MemLp gx 2 (volume.restrict unitDisk)) (hy:MemLp gy 2 (volume.restrict unitDisk))
    (hg:WeakGradientOn unitDisk f gx gy) :
    MemLp (f ∘ (similarity a ha).symm) 2 (volume.restrict (stockDomain a)) ∧
    MemLp (transportX a ha gx gy) 2 (volume.restrict (stockDomain a)) ∧
    MemLp (transportY a ha gx gy) 2 (volume.restrict (stockDomain a)) ∧
    WeakGradientOn (stockDomain a) (f ∘ (similarity a ha).symm) (transportX a ha gx gy) (transportY a ha gx gy) := by
  have hL := transported_gradient_memLp a ha gx gy hx hy
  exact ⟨transported_memLp a ha f hf,hL.1,hL.2,actual_similarity_weak_gradient a ha f gx gy hg⟩
end WP.V5.Spectral.StockWeakSimilarity
