import WPBlueprint.Chapters.V5.Conventions
import WPBlueprint.Chapters.V5.Kernels
import WPBlueprint.Chapters.V5.Comparison
import WPBlueprint.Chapters.V5.Marked
import WPBlueprint.Chapters.V5.HigherOrder
import WPBlueprint.Chapters.V5.Extraction
import WPBlueprint.Chapters.V5.Coefficients
import WPBlueprint.Chapters.V5.ShortCurves
import WPBlueprint.Chapters.V5.Critical
import WPBlueprint.Chapters.V5.Moving
import WPBlueprint.Chapters.V5.Dense
import WPBlueprint.Chapters.V5.Windows
import WPBlueprint.Chapters.V5.Local
import WPBlueprint.Chapters.V5.Brownian
import WPBlueprint.Chapters.V5.ClassicalVolumes
import WPBlueprint.Chapters.V5.ClassicalSpectra
import WPBlueprint.Chapters.V5.ClassicalProbability
import WPBlueprint.Chapters.V5.Auxiliary
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5 stage one: mathematical proof structure" =>

# v5 stage one: mathematical proof structure

The author-revised v5 passed conditional stage-one acceptance at G1. The stage-two proof supplies M.1 Step 4 on the original cuts. Full acceptance remains under review. The v3 chapters preserve the statements and accepted proofs of the earlier version.

The register contains 1016 mathematical nodes: all 135 initially inventoried numbered targets, additional definitions, proof-essential equations and prose claims, independently classified classical inputs, and accepted auxiliary results. These counts describe the inventory, not the number of proved paper results.

The graph retains the original four categories: Paper Definitions, Paper Contributions, External Inputs, and Verification Pending. Statement-side uses record definitions and statement prerequisites; proof-side uses record actual proof inputs. Background links do not create graph edges.

Read the volume proof along the positive recursion, harmonic comparison, marked normalization, higher-order expansion and coefficient-extraction branches. The weaker volume-ratio limits have a separate proof from their sharp rates. All-degree coefficients use the positive comparison and log-concavity branch.

The spectral branches share volume and geometric count inputs, but their cusp regimes differ. Fixed-window arguments reuse deterministic recording and collision constructions, rather than finite-critical probability theorems. The local-law and Brownian branches have their own geometric and probability inputs; they do not require the spectral theorems. The JT/instanton discussion provides a separate explanatory dictionary and is not a premise of the volume proofs.

Source chips record versioned physical PDF pages. For author-PDF overrides the primary chips are PDF-only; retained original TeX spans are historical evidence. Synthetic Blueprint labels are never presented as source-native anchors. Verification-pending classical inputs require an exact independent statement/source check or a direct proof before they may be deferred in stage one.

Progress comes from actual Lean associations. The graph records links to declarations. Full verification also checks every dependency, explicit premise and concrete realization. Auxiliary transfer results do not establish the actual volume remainders, spectral laws or geometric limits.

:::source_document "paper-v5"
%%%
title := "Uniform large-genus asymptotics of Weil–Petersson volumes, v5"
kind := .pdf
pdf := "source/paper-v5.pdf"
%%%
:::

:::source_document "paper-v5-author-W-2026-11-15"
%%%
title := "Author-supplied v5 revision: common-boundary cuts and retained Appendix W corrections"
kind := .pdf
pdf := "source/paper_v5_new.pdf"
%%%
:::

:::source_document "paper-v5-author-V4-2026-12-01"
%%%
title := "Author-supplied v5 revision of the determinant-pole count in Appendix V.4"
kind := .pdf
pdf := "source/paper-v5-author-V4-2026-12-01.pdf"
%%%
:::

{include 0 WPBlueprint.Chapters.V5.Conventions}
{include 0 WPBlueprint.Chapters.V5.Kernels}
{include 0 WPBlueprint.Chapters.V5.Comparison}
{include 0 WPBlueprint.Chapters.V5.Marked}
{include 0 WPBlueprint.Chapters.V5.HigherOrder}
{include 0 WPBlueprint.Chapters.V5.Extraction}
{include 0 WPBlueprint.Chapters.V5.Coefficients}
{include 0 WPBlueprint.Chapters.V5.ShortCurves}
{include 0 WPBlueprint.Chapters.V5.Critical}
{include 0 WPBlueprint.Chapters.V5.Moving}
{include 0 WPBlueprint.Chapters.V5.Dense}
{include 0 WPBlueprint.Chapters.V5.Windows}
{include 0 WPBlueprint.Chapters.V5.Local}
{include 0 WPBlueprint.Chapters.V5.Brownian}
{include 0 WPBlueprint.Chapters.V5.ClassicalVolumes}
{include 0 WPBlueprint.Chapters.V5.ClassicalSpectra}
{include 0 WPBlueprint.Chapters.V5.ClassicalProbability}
{include 0 WPBlueprint.Chapters.V5.Auxiliary}
