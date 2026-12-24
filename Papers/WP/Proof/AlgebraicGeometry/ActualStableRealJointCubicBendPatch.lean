import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAnglePhysicalExact

/-! Transport a fixed finite family of centered phase patches across cut levels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

variable {b : ℝ} (L : MeasuredCut hr t b) (hp : L.projection = K.projection)
variable {i : Index (families (stable_succ hr))}

def transferPatch (p : K.PhasePatch i) : L.PhasePatch i where
  weight := p.weight
  orbit := p.orbit
  shift := p.shift
  unit := p.unit
  outer := p.outer
  domain := p.domain
  bounds := p.bounds
  regular := by rw [hp]; exact p.regular
  isOpen := p.isOpen
  covered := p.covered
  small := p.small
  compact := p.compact
  inside := p.inside
  phase := by
    simp only [PhaseAt, moment, hp]
    exact p.phase

def patchEmbedding (i : Index (families (stable_succ hr))) : K.PhasePatch i ↪ L.PhasePatch i where
  toFun := K.transferPatch L hp
  inj' := Function.LeftInverse.injective (g := L.transferPatch K hp.symm) (fun _ => rfl)

def transferList (S : K.PatchList) : L.PatchList :=
  fun l => (S l).map (K.patchEmbedding L hp (i₀ l))

theorem transfer_weight (S : K.PatchList) :
    L.weightTotal (K.transferList L hp S) = K.weightTotal S := by
  funext j y
  simp only [weightTotal, transferList, Finset.sum_map]
  rfl

theorem transfer_angle (S : K.PatchList) :
    L.angleTotal (K.transferList L hp S) = K.angleTotal S := by
  funext j
  simp only [angleTotal, transferList, Finset.sum_map]
  rfl

theorem transfer_bend (S : K.PatchList) :
    L.bendTotal (K.transferList L hp S) = K.bendTotal S := by
  funext j
  simp only [bendTotal, transferList, Finset.sum_map]
  rfl

theorem transfer_full (S : K.PatchList) (hS : K.FullBand S) :
    L.FullBand (K.transferList L hp S) := by
  constructor
  · intro l p h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp h
    exact hS.1 l q hq
  obtain ⟨r, hr', hc⟩ := hS.2
  refine ⟨min r (b / 2), lt_min hr' (half_pos L.positive), ?_⟩
  intro j y hy hm
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hm
  have hμ : L.moment j = K.moment j := by rw [moment, moment, hp]
  rw [hμ] at h₁
  exact ⟨by rw [unitRegion, K.transfer_weight L hp]; exact (hc j y hy h₁).1, hy, h₂⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
