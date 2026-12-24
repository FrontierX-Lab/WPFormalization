import Mathlib

/-! Appendix N.3, Step 4. The original finite graph energy counts each
unoriented edge once. Clipping a unit potential gives a genuine plateau on
the whole fixed graph ball without increasing its support. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set SimpleGraph
open scoped Classical BigOperators

namespace WP.V5.Spectral.PlanarCutoffs

universe u

variable {V : Type u}

/-- The squared difference on the original unoriented graph edge. -/
def edgeEnergy (h : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => (h a-h b)^2,fun _ _ => by ring⟩

@[simp] lemma edgeEnergy_mk (h : V → ℝ) (a b : V) :
    edgeEnergy h s(a,b) = (h a-h b)^2 := rfl

lemma edge_energy_nonneg (h : V → ℝ) (e : Sym2 V) : 0 ≤ edgeEnergy h e :=
  e.inductionOn (fun a b => sq_nonneg (h a-h b))

variable [Fintype V]

/-- Literal network energy with unit conductances and no orientation factor. -/
def graphEnergy (G : SimpleGraph V) (h : V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, edgeEnergy h e

lemma graph_energy_nonneg (G : SimpleGraph V) (h : V → ℝ) : 0 ≤ graphEnergy G h :=
  Finset.sum_nonneg (fun e _ => edge_energy_nonneg h e)

omit [Fintype V] in
private lemma walk_energy_nonneg {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : V → ℝ) :
    0 ≤ (p.edges.map (edgeEnergy h)).sum := by
  induction p with
  | nil => simp
  | cons e p ih =>
    simp only [Walk.edges_cons,List.map_cons,List.sum_cons]
    exact add_nonneg (edge_energy_nonneg _ _) ih

omit [Fintype V] in
private theorem walk_square_le_length_mul_energy {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (h : V → ℝ) :
    (h a-h b)^2 ≤ (p.length:ℝ)*(p.edges.map (edgeEnergy h)).sum := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    let Q := (p.edges.map (edgeEnergy h)).sum
    let m : ℝ := p.length
    let A : ℝ := |h a-h b|
    have hm : 0 ≤ m := by positivity
    have hQ : 0 ≤ Q := walk_energy_nonneg p h
    have hA : 0 ≤ A := abs_nonneg _
    have htail : |h b-h c| ≤ Real.sqrt m*Real.sqrt Q := by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      rw [sq_abs,mul_pow,Real.sq_sqrt hm,Real.sq_sqrt hQ]
      exact ih
    have htri : |h a-h c| ≤ A+Real.sqrt m*Real.sqrt Q :=
      (abs_sub_le (h a) (h b) (h c)).trans (add_le_add le_rfl htail)
    calc
      _ = |h a-h c|^2 := (sq_abs _).symm
      _ ≤ (A+Real.sqrt m*Real.sqrt Q)^2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr htri
      _ ≤ (A+Real.sqrt m*Real.sqrt Q)^2 + (A*Real.sqrt m-Real.sqrt Q)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (m+1)*(A^2+Q) := by
        calc
          _ = (Real.sqrt m^2+1)*(A^2+Real.sqrt Q^2) := by ring
          _ = _ := by rw [Real.sq_sqrt hm,Real.sq_sqrt hQ]
      _ = _ := by simp only [m,A,Q,Walk.length_cons,Walk.edges_cons,Nat.cast_add,Nat.cast_one,
        List.map_cons,List.sum_cons,edgeEnergy_mk,sq_abs]

private theorem path_energy_le_graph_energy {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (h : V → ℝ) :
    (p.edges.map (edgeEnergy h)).sum ≤ graphEnergy G h := by
  rw [←List.sum_toFinset _ hp.isTrail.edges_nodup]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro edge hedge
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hedge))
  · exact fun edge _ _ => edge_energy_nonneg h edge

/-- The exact pathwise Cauchy–Schwarz bound for graph distance. Repeated
edges are removed by shortening the walk before comparing its energy with
the finite graph sum. -/
theorem graph_square_difference_le {G : SimpleGraph V} {a b : V} {m : ℕ}
    (hd : G.edist a b ≤ m) (h : V → ℝ) :
    (h a-h b)^2 ≤ (m:ℝ)*graphEnergy G h := by
  have hne : G.edist a b ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hd
  obtain ⟨p,hp⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp hne).exists_walk_length_eq_edist
  let q := p.toPath
  have hplen : p.length ≤ m := by exact_mod_cast (hp.trans_le hd)
  have hq : q.val.length ≤ m :=
    p.length_bypass_le_length.trans hplen
  calc
    _ ≤ (q.val.length:ℝ)*(q.val.edges.map (edgeEnergy h)).sum :=
      walk_square_le_length_mul_energy q.val h
    _ ≤ (m:ℝ)*graphEnergy G h := mul_le_mul (by exact_mod_cast hq)
      (path_energy_le_graph_energy q.val q.property h)
      (walk_energy_nonneg q.val h) (by positivity)

private def plateauValue (t : ℝ) : ℝ := min 1 (2*t)

private lemma plateauValue_lipschitz : LipschitzWith 2 plateauValue := by
  have ht : LipschitzWith (2:NNReal) (fun t : ℝ => 2*t) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq,show ((2:NNReal):ℝ)=2 by norm_num,←mul_sub,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),le_rfl]
  change LipschitzWith 2 (fun t : ℝ => min (1:ℝ) (2*t))
  simpa only [zero_max] using
    (LipschitzWith.const (1:ℝ) : LipschitzWith 0 (fun _ : ℝ => (1:ℝ))).min ht

private lemma plateau_energy_le (G : SimpleGraph V) (h : V → ℝ) :
    graphEnergy G (plateauValue ∘ h) ≤ 4*graphEnergy G h := by
  unfold graphEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro edge _
  induction edge using Sym2.inductionOn with
  | _ a b =>
    simp only [edgeEnergy_mk,Function.comp_apply]
    have hLip := plateauValue_lipschitz.dist_le_mul (h a) (h b)
    simp only [Real.dist_eq,show ((2:NNReal):ℝ)=2 by norm_num] at hLip
    calc
      _ = |plateauValue (h a)-plateauValue (h b)|^2 := (sq_abs _).symm
      _ ≤ (2*|h a-h b|)^2 :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hLip
      _ = _ := by rw [mul_pow,sq_abs]; norm_num

/-- The finite-network plateau used in N.1. For any original unit
potential supported in `B`, the cutoff is one on the whole original radius
`m` graph ball, keeps that support, and costs at most four times its energy. -/
theorem graph_plateau {G : SimpleGraph V} (root : V) (B : Finset V) (m : ℕ)
    (h : V → ℝ) (hrange : ∀ v, 0 ≤ h v ∧ h v ≤ 1) (hroot : h root = 1)
    (hsupport : ∀ v ∉ B, h v = 0) (hsmall : (m:ℝ)*graphEnergy G h ≤ 1/4) :
    ∃ f : V → ℝ, (∀ v,0 ≤ f v ∧ f v ≤ 1) ∧
      (∀ v ∉ B,f v = 0) ∧ (∀ v, G.edist root v ≤ m → f v = 1) ∧
      graphEnergy G f ≤ 4*graphEnergy G h := by
  refine ⟨plateauValue ∘ h,?_,?_,?_,plateau_energy_le G h⟩
  · intro v
    exact ⟨le_min zero_le_one (mul_nonneg (by norm_num) (hrange v).1),min_le_left _ _⟩
  · intro v hv
    simp [plateauValue,hsupport v hv]
  · intro v hv
    have hsq := (graph_square_difference_le hv h).trans hsmall
    rw [hroot] at hsq
    have hv' := (sq_le_sq₀ (sub_nonneg.mpr (hrange v).2) (by norm_num : (0:ℝ) ≤ 1/2)).mp
      (hsq.trans_eq (by norm_num))
    show min 1 (2*h v) = 1
    exact min_eq_left (by linarith)

end WP.V5.Spectral.PlanarCutoffs
