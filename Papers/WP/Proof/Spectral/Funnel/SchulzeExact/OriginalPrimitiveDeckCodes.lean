import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompactCyclicRepresentatives
import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Shortest
import Papers.WP.Proof.Spectral.Funnel.Word.FunnelIntegerPowers

/-! Original cyclic representatives in the literal source subgroup, at
every waist including zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Spectral.FunnelWordProof WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open FreeGroup

def sourceParameter (s : ℝ≥0) : ℝ := 2 * Real.cosh ((s : ℝ) / 4)

theorem sourceParameter_le (s : ℝ≥0) : 2 ≤ sourceParameter s := by
  unfold sourceParameter
  linarith only [Real.one_le_cosh ((s : ℝ) / 4)]

/-- The free word map into the original SL subgroup at a nonnegative waist. -/
def originalWordHom (s : ℝ≥0) : FreeGroup Bool →* sourceGroup s :=
  MonoidHom.codRestrict (sourceHom (sourceParameter s)) (sourceGroup s) (fun x => by
    change sourceHom (sourceParameter s) x ∈ twoParabolicSLGroup (sourceParameter s)
    rw [twoParabolicSLGroup_eq_range]
    exact ⟨x,rfl⟩)

def originalGenerator (s : ℝ≥0) (a : Bool) : sourceGroup s := originalWordHom s (of a)

@[simp] theorem originalGenerator_val (s : ℝ≥0) (a : Bool) :
    (originalGenerator s a : SL(2, ℝ)) = sourceGenerator (sourceParameter s) a := by
  change sourceHom (sourceParameter s) (of a) = _
  simp [sourceHom]

theorem originalWordHom_blockLetters (s : ℝ≥0) (ps : List Block) :
    originalWordHom s (mk (blockLetters true ps)) =
      blockProduct (originalGenerator s true) (originalGenerator s false) ps := by
  apply Subtype.ext
  change sourceHom (sourceParameter s) (mk (blockLetters true ps)) =
    (blockProduct (originalGenerator s true) (originalGenerator s false) ps).val
  rw [sourceHom_blockLetters]
  have hm := map_block_product (sourceGroup s).subtype (originalGenerator s true)
    (originalGenerator s false) ps
  simpa using hm.symm

private theorem gen_power_trace (s : ℝ≥0) (b : Bool) (m : ℤ) :
    Matrix.trace ((originalGenerator s b).val ^ m).val = 2 := by
  rw [originalGenerator_val]
  cases b
  · simp only [sourceGenerator, Bool.false_eq_true, ↓reduceIte, parabolicB_zpow]
    norm_num [parabolicB,Matrix.trace_fin_two]
  · simp only [sourceGenerator, ↓reduceIte, parabolicA_zpow]
    norm_num [parabolicA,Matrix.trace_fin_two]

private theorem no_original_peripheral (s : ℝ≥0) (g : sourceGroup s)
    (hg : 2 < |Matrix.trace g.val.val|) :
    NoPeripheralPower (originalGenerator s true) (originalGenerator s false) g := by
  have hh (b : Bool) (m : ℤ) : ¬IsConj g ((originalGenerator s b) ^ m) := by
    intro hc
    obtain ⟨d,hd⟩ := isConj_iff.mp ((sourceGroup s).subtype.map_isConj hc)
    change d * g.val * d⁻¹ = (originalGenerator s b).val ^ m at hd
    have hTrace := congrArg (fun A : SL(2, ℝ) => Matrix.trace A.val) hd
    rw [trace_conjugate,gen_power_trace] at hTrace
    norm_num [hTrace] at hg
  exact fun m => ⟨hh true m,hh false m⟩

private theorem original_exists_blocks (s : ℝ≥0) (g : sourceGroup s) :
    ∃ ps : List Block,
      blockProduct (originalGenerator s true) (originalGenerator s false) ps = g := by
  let w := sourceParameter s
  obtain ⟨ps, hps⟩ := code_exists_of_mem_closure (parabolicA w) (parabolicB w) g.val g.property
  refine ⟨ps,Subtype.ext ?_⟩
  have hm := map_block_product (sourceGroup s).subtype (originalGenerator s true)
    (originalGenerator s false) ps
  change (blockProduct (originalGenerator s true) (originalGenerator s false) ps).val = _ at hm
  rw [hm]
  simpa [sourceGenerator,w] using hps

theorem original_hyperbolic_exists_nonzero_blocks (s : ℝ≥0) (g : sourceGroup s)
    (hg : 2 < |Matrix.trace g.val.val|) :
    ∃ ps : List Block, ps ≠ [] ∧ (∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
      IsConj g (originalWordHom s (mk (blockLetters true ps))) := by
  obtain ⟨ps,hps⟩ := original_exists_blocks s g
  obtain ⟨ls,hls,hNZ,hConj⟩ := exists_nonzero_cyclic_blocks _ _ _
    (no_original_peripheral s g hg) ⟨ps, by simpa only [hps] using IsConj.refl g⟩
  refine ⟨ls,hls,hNZ,?_⟩
  rw [originalWordHom_blockLetters]
  exact hConj

def originalUnitBlock (s : ℝ≥0) (b : Bool) : sourceGroup s :=
  let m : ℤ := if b then 1 else -1
  blockElement (originalGenerator s true) (originalGenerator s false) (m,m)

private theorem blockProduct_replicate {s : ℝ≥0} (A B : sourceGroup s) (p : Block) (n : ℕ) :
    blockProduct A B (List.replicate n p) = blockElement A B p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, block_product_cons, ih, pow_succ']

private theorem no_prime_conj_large_pow {s : ℝ≥0} {g : sourceGroup s}
    (hPrim : ∀ a : sourceGroup s, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g)
    {a : sourceGroup s} {n : ℕ} (hn : 2 ≤ n) (hConj : IsConj g (a ^ n)) : False := by
  obtain ⟨c,hc⟩ := isConj_iff.mp hConj.symm
  apply hPrim (c * a * c⁻¹) n hn
  rw [conj_pow]
  exact hc

/-- Every original primitive hyperbolic deck matrix is genuinely conjugate
in the source group to one with axis meeting the ball or a single unit block. -/
theorem conjugate_original_axis_or_unit_block {R : ℝ} (hR : CompactOrbitSectorRadius R)
    (s : ℝ≥0) (g : sourceGroup s) (hg : 2 < |Matrix.trace g.val.val|)
    (hPrim : ∀ a : sourceGroup s, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g) :
    (∃ k : sourceGroup s, IsConj g k ∧ HasCompactAxis k.val R) ∨
      (∃ b : Bool, IsConj g (originalUnitBlock s b)) := by
  obtain ⟨ps,hps,hNZ,hConj⟩ := original_hyperbolic_exists_nonzero_blocks s g hg
  have hHyper : 2 < |Matrix.trace (sourceHom (sourceParameter s) (mk (blockLetters true ps))).val| := by
    obtain ⟨c,hc⟩ := isConj_iff.mp ((sourceGroup s).subtype.map_isConj hConj)
    change c * g.val * c⁻¹ = sourceHom (sourceParameter s) (mk (blockLetters true ps)) at hc
    rw [← hc, trace_conjugate]
    exact hg
  rcases compact_axis_or_unit_blocks hR (sourceParameter s) (sourceParameter_le s)
      ps hps hNZ hHyper with ⟨L,hL,hAxis⟩ | ⟨b,hb⟩
  · exact Or.inl ⟨originalWordHom s (mk L), hConj.trans ((originalWordHom s).map_isConj hL), hAxis⟩
  · let m : ℤ := if b then 1 else -1
    have hCode : originalWordHom s (mk (blockLetters true ps)) =
        originalUnitBlock s b ^ ps.length := by
      calc
        _ = blockProduct (originalGenerator s true) (originalGenerator s false) ps :=
          originalWordHom_blockLetters s ps
        _ = blockProduct (originalGenerator s true) (originalGenerator s false)
              (List.replicate ps.length (m,m)) :=
          congrArg (blockProduct (originalGenerator s true) (originalGenerator s false)) hb
        _ = _ := blockProduct_replicate _ _ _ _
    rw [hCode] at hConj
    have hn : ps.length = 1 := by
      by_contra! he
      have hpos := List.length_pos_iff.mpr hps
      exact no_prime_conj_large_pow hPrim (by omega) hConj
    exact Or.inr ⟨b,by simpa [hn] using hConj⟩

end WP.V5.Spectral.SchulzeExact
