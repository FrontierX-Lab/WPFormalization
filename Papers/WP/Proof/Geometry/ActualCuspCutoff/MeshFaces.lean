import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshNet
/-! Three-site faces with approximate power centers. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

/-- Triples that admit a common near-minimum of power. -/
def Face (N : Net F V) (w : V → ℝ) :=
  {S : Finset V // S.card = 3 ∧ ∃ z, ∀ i ∈ S, N.near w z (2000 * ε) i}

instance [Finite V] : Finite (N.Face w) := by unfold Face; infer_instance

namespace Face

variable (T : N.Face w)

def set : Finset V := T.val

theorem card : T.set.card = 3 := T.property.1

def center : X := T.property.2.choose

theorem center_near {i : V} (hi : i ∈ T.set) :
    N.near w T.center (2000 * ε) i := T.property.2.choose_spec i hi

theorem radius (hw : Good w) {i : V} (hi : i ∈ T.set) :
    F.d T.center (N.site i) ≤ 2 :=
  N.near_dist hw (by linarith [F.small] : 2000 * ε ≤ 1) (T.center_near hi)

def order : Fin 3 ≃ T.set :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, T.card] : Fintype.card T.set = 3)).symm

def vertex (j : Fin 3) : V := (T.order j).val

theorem injective : Function.Injective T.vertex :=
  Subtype.val_injective.comp T.order.injective

theorem mem (j : Fin 3) : T.vertex j ∈ T.set := (T.order j).property

theorem mem_iff {i : V} : i ∈ T.set ↔ i ∈ range T.vertex := by
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := T.order.surjective ⟨i, hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j, rfl⟩
    exact T.mem j

theorem cases {i : V} (hi : i ∈ T.set) :
    i = T.vertex 0 ∨ i = T.vertex 1 ∨ i = T.vertex 2 := by
  obtain ⟨j, rfl⟩ := T.mem_iff.mp hi
  fin_cases j <;> simp

theorem ext {S : N.Face w} (h : T.set = S.set) : T = S := Subtype.ext h

theorem card_image [DecidableEq V] :
    Finset.univ.image T.vertex = T.set := by
  ext i
  rw [T.mem_iff]
  simp [mem_range]

theorem pair {i j : V} (hi : i ∈ T.set) (hj : j ∈ T.set) :
    |N.power w T.center i - N.power w T.center j| ≤ 2000 * ε := by
  rw [abs_le]
  constructor <;> linarith [T.center_near hi j, T.center_near hj i]

theorem cluster (hw : Good w) :
    N.Cluster w T.center (N.power w T.center (T.vertex 0))
      (T.vertex 0) (T.vertex 1) (T.vertex 2) := by
  have h (j : Fin 3) :
      N.close w T.center (N.power w T.center (T.vertex 0)) (10 ^ 11 * ε) (T.vertex j) :=
    ⟨(T.radius hw (T.mem j)).trans (by norm_num),
      (T.pair (T.mem j) (T.mem 0)).trans (by linarith [F.positive])⟩
  exact ⟨T.injective.ne (by decide), T.injective.ne (by decide), T.injective.ne (by decide),
    h 0, h 1, h 2⟩

theorem gap (hw : Good w) (h : N.protectedSites w) (hl : l ∉ T.set) :
    N.power w T.center (T.vertex 0) + 10 ^ 11 * ε < N.power w T.center l := by
  by_contra! hn
  have he : N.near w T.center (10 ^ 11 * ε + 2000 * ε) l := by
    intro i
    linarith [T.center_near (T.mem 0) i]
  have hd := N.near_dist hw (by linarith [F.small] : 10 ^ 11 * ε + 2000 * ε ≤ 1) he
  have hn' (j : Fin 3) : l ≠ T.vertex j := fun hh => hl (hh ▸ T.mem j)
  have c := T.cluster hw
  apply h _ _ _ _ _ _ c.ij c.ik c.jk (hn' 0) (hn' 1) (hn' 2) c.ci c.cj c.ck
  refine ⟨hd.trans (by norm_num), ?_⟩
  rw [abs_le]
  constructor <;> linarith [T.center_near (T.mem 0) l, F.positive]

end Face

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
