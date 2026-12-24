import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFrameReading

/-! The special-linear frame of the moving developing map gives the local connection model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {p : ℂ} {q : ℂ → ℂ} {J : E →L[ℝ] E} {φ : E × ℂ → ℝ}
    {v : E} {A : ℝ × ℂ → SL₂}
local notation "D₀" => (ver E 1, ver E Complex.I)

def flowPosition (x v : E) (F : ℝ × ℂ → ℂ) (a : ℝ × ℂ) : E × ℂ :=
  (x + a.1 • v, F a)

def movingFrame (x v : E) (g l : E × ℂ → ℂ) (F : ℝ × ℂ → ℂ) (c : ℝ × ℂ → ℝ)
    (a : ℝ × ℂ) : SL₂ :=
  halfFrame (g (flowPosition x v F a)) (branchAngle (l (flowPosition x v F a)) (c a))

variable {g l : E × ℂ → ℂ} {F : ℝ × ℂ → ℂ} {c : ℝ × ℂ → ℝ} {s : ℝ}

theorem position_smooth (x v : E) (h : SmoothAt F (s, p)) :
    ContDiffAt ℝ ∞ (flowPosition x v F) (s, p) :=
  (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).prodMk h

theorem movingFrame_smooth (hf : SmoothAt F (s, p)) (hc : ContDiffAt ℝ ∞ c (s, p))
    (h : FrameReading φ g l (flowPosition x v F (s, p))) :
    ContDiffAt ℝ ∞ (mat (movingFrame x v g l F c)) (s, p) := by
  have hd := position_smooth x v hf
  have hl := Complex.imCLM.contDiff.contDiffAt.comp _ (h.2.1.comp _ hd)
  exact halfFrame_smooth (h.1.comp _ hd)
    (((hl.sub contDiffAt_const).add hc).div_const _) h.2.2.1

theorem movingFrame_model (hf : SmoothAt F (s, p))
    (h : ∀ᶠ y in 𝓝 (flowPosition x v F (s, p)), FrameReading φ g l y) :
    ModelFrame φ (x + s • v) p s (movingFrame x v g l F c) F c := by
  obtain ⟨_, _, hy, hd, hl, _⟩ := h.self_of_nhds
  refine ⟨fun z => g (x + s • v, z), fun z => l (x + s • v, z), 1, hd, hy, hl, ?_, ?_⟩
  · have hu : Tendsto (fun z => (x + s • v, z)) (𝓝 (F (s, p)))
        (𝓝 (flowPosition x v F (s, p))) := (continuous_const.prodMk continuous_id).tendsto _
    exact (hu.eventually h).mono fun _ hh => hh.2.2.2.2.2
  have hu : Tendsto (fun z => (s, z)) (𝓝 p) (𝓝 (s, p)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [hu.eventually ((position_smooth x v hf).continuousAt.tendsto.eventually h)]
    with z hz
  rw [one_mul]
  exact halfFrame_matrix _ hz.2.2.1

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
