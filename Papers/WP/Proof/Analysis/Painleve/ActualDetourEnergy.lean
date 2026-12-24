import Papers.WP.Proof.Analysis.Painleve.ActualDetourPieceLift
import Papers.WP.Proof.Analysis.Painleve.FinitePieceEnergySum

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set HuYanDetour
open scoped BigOperators

/-- The exact speed of a transformed actual line/arc piece gives its actual
PI energy variation, once its constructed germ lift has been identified. -/
theorem physical_piece_energy_bound (Ψ : ℂ → SolutionGerm) (z₀ : ℂ) {d : ℂ}
    (hd : ‖d‖=1) (p : Piece) {A : ℝ}
    (hcont : ContinuousOn (fun t => Ψ (physicalPiece z₀ d p t)) (Icc 0 1))
    (hproperties : ∀ t∈Icc (0 : ℝ) 1, Regular (Ψ (physicalPiece z₀ d p t)) ∧
      ‖value (Ψ (physicalPiece z₀ d p t))‖≤A ∧
      (Ψ (physicalPiece z₀ d p t)).point=physicalPiece z₀ d p t) :
    ‖energyValue (Ψ (physicalPiece z₀ d p 1))-energyValue (Ψ (physicalPiece z₀ d p 0))‖≤
      12*A*p.cost := by
  have he := energy_sub_bound (convex_Icc (0 : ℝ) 1) hcont
    (fun t ht => (hproperties t ht).1)
    (d := fun t => p.velocity t*d)
    (fun t ht => ((physicalPiece_hasDerivAt z₀ d p t).hasDerivWithinAt).congr
      (fun s hs => (hproperties s hs).2.2) (hproperties t ht).2.2)
    (fun t ht => (hproperties t ht).2.1)
    (fun t _ => (physicalPiece_speed hd p t).le)
    (show (0 : ℝ)∈Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ)∈Icc 0 1 by constructor <;> norm_num)
  simpa only [sub_zero,norm_one,mul_one] using he

/-- The actual current line energy is controlled by the explicitly constructed
finite circular detour. Disk compatibility, actual regular lifts, all endpoint
germ identifications and the total variation bound are derived in this proof.
The disks cover only the known bad portions of this existing line; no future
continuation or energy estimate is an input. -/
theorem actual_line_energy_bound_of_disks {n : ℕ} {c : Fin n → ℝ} {r R L A : ℝ} {z₀ d : ℂ}
    (hr : 0<r) (hrR : r<R) (hL : 0≤L) (hA : 0≤A) (hd : ‖d‖=1)
    (hmono : Monotone c) (hc : ∀ i, c i∈Icc 0 L)
    (hfirst : ∀ hn : 0<n, r≤c ⟨0,hn⟩)
    (hgap : ∀ (i : ℕ) (hi : i+1<n), r<c ⟨i+1,hi⟩-c ⟨i,by omega⟩)
    (hfull : ∀ i, c i+r≤L)
    (F : ∀ i, C(Metric.ball (z₀+(c i : ℂ)*d) R,SolutionGerm))
    (hF : ∀ i z, (F i z).point=(z : ℂ))
    {Γ : ℝ → SolutionGerm} (hΓ : ContinuousOn Γ (Icc 0 L))
    (hbase : ∀ t∈Icc 0 L, (Γ t).point=z₀+(t : ℂ)*d)
    (hanchor : ∀ i, Γ (c i)=F i ⟨z₀+(c i : ℂ)*d,Metric.mem_ball_self (hr.trans hrR)⟩)
    (hcircle : ∀ i (z : Metric.ball (z₀+(c i : ℂ)*d) R),
      dist (z : ℂ) (z₀+(c i : ℂ)*d)=r → Regular (F i z) ∧ ‖value (F i z)‖≤A)
    (hgood : ∀ t∈Icc 0 L, (∀ i, r≤dist (z₀+(t : ℂ)*d) (z₀+(c i : ℂ)*d)) →
      Regular (Γ t) ∧ ‖value (Γ t)‖≤A) :
    ‖energyValue (Γ L)-energyValue (Γ 0)‖≤12*A*Real.pi*L := by
  let Ψ := lineDiskAssignment c R z₀ d F Γ
  have hd0 : d≠0 := by intro he; simp only [he,norm_zero] at hd; norm_num at hd
  obtain ⟨P,hstart,hfinish,hjoin,hloc,havoid,hcost⟩ :=
    exists_finite_indexed_detour c r L hr hL hmono hfirst (fun i => (hc i).2) hgap
  have hend : finiteEndpoint c r L=L := by
    unfold finiteEndpoint
    split_ifs with hn
    · exact max_eq_left (hfull _)
    · rfl
  rw [hend] at hfinish
  have hsteps : ∀ k, ‖energyValue (Ψ (physicalPiece z₀ d (P k) 1))-
      energyValue (Ψ (physicalPiece z₀ d (P k) 0))‖≤12*A*(P k).cost := by
    intro k
    have hp := actual_detour_piece_lift hr hrR hd F hF hΓ hbase hc hanchor hcircle hgood
      (P k) (hloc k) (havoid k)
    exact physical_piece_energy_bound Ψ z₀ hd (P k) hp.1 hp.2
  have he := finite_piece_variation_bound (2*n) P
    (fun z => energyValue (Ψ (z₀+z*d))) (fun k => 12*A*(P k).cost) hjoin hsteps
  change ‖energyValue (Ψ (z₀+(P (Fin.last (2*n))).eval 1*d))-
    energyValue (Ψ (z₀+(P 0).eval 0*d))‖≤_ at he
  rw [hstart,hfinish] at he
  have hzero : Ψ (z₀+((0 : ℝ) : ℂ)*d)=Γ 0 :=
    lineDiskAssignment_eq_line F hF hΓ hbase hc (hr.trans hrR) hd0 hanchor ⟨le_rfl,hL⟩
  have hlast : Ψ (z₀+(L : ℂ)*d)=Γ L :=
    lineDiskAssignment_eq_line F hF hΓ hbase hc (hr.trans hrR) hd0 hanchor ⟨hL,le_rfl⟩
  simp only [Complex.ofReal_zero] at hzero
  rw [hlast,hzero,←Finset.mul_sum] at he
  calc
    _ ≤ 12*A*∑ k, (P k).cost := he
    _ ≤ 12*A*(Real.pi*L) := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by ring

end WP.Analysis.PainleveGerms.SolutionGerm
