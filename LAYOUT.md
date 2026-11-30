# Repository Layout

The repository is organized as follows:

- [`SpectralThm`](SpectralThm) contains the main Lean development, built on `ToMathlib`;
  [`SpectralThm.lean`](SpectralThm.lean) imports all of it.
    - [`ProjectionValuedMeasure`](SpectralThm/ProjectionValuedMeasure): projection-valued
      measures and the integral `L^∞(E) → H →L[ℂ] H` (Rudin, *Functional Analysis*, 12.17–12.21).
    - [`SpectralTheorem.lean`](SpectralThm/SpectralTheorem.lean): the spectral measure of a normal
      operator (Rudin 12.22–12.23).
    - [`BorelFunctionalCalculus.lean`](SpectralThm/BorelFunctionalCalculus.lean) and
      [`BorelFunctionalCalculus/Spectrum.lean`](SpectralThm/BorelFunctionalCalculus/Spectrum.lean):
      the Borel functional calculus of a normal operator, spectral mapping and composition.
- [`ToMathlib`](ToMathlib) (a separate Lean library, imported by
  [`ToMathlib.lean`](ToMathlib.lean)) contains general prerequisites missing from Mathlib, each
  at the path it would have in Mathlib (so that it can be upstreamed file by file). It does not
  import anything from `SpectralThm`.
    - [`MeasureTheory/Measure/Complex`](ToMathlib/MeasureTheory/Measure/Complex):
      the integral `∫ᶜ` of complex functions against complex measures, conjugate measures,
      finite measures as complex measures, polar decomposition.
    - [`MeasureTheory/VectorMeasure/Variation`](ToMathlib/MeasureTheory/VectorMeasure/Variation):
      finiteness of the variation in finite dimensions.
    - [`MeasureTheory/Measure/Regular.lean`](ToMathlib/MeasureTheory/Measure/Regular.lean):
      sums of regular measures are regular.
    - [`MeasureTheory/Integral/SetToLinfty.lean`](ToMathlib/MeasureTheory/Integral/SetToLinfty.lean):
      `setToLinfty'`, the `L^∞` analogue of `setToL1`.
    - [`MeasureTheory/Function/LInfty.lean`](ToMathlib/MeasureTheory/Function/LInfty.lean)
      and [`LInfty/Spectrum.lean`](ToMathlib/MeasureTheory/Function/LInfty/Spectrum.lean):
      `L^∞` as a commutative C⋆-algebra; its spectrum is the essential range.
    - [`MeasureTheory/Function`](ToMathlib/MeasureTheory/Function): additions to
      `AEEqFun`, `LpSpace/Basic` (star structure on `Lp`), `SimpleFuncDenseLp` (density of
      simple functions in `L^∞`) and `EssRange` (the essential range).
    - [`Topology/ContinuousMap`](ToMathlib/Topology/ContinuousMap) (`C₀` and `C_c`
      helpers), [`Analysis/Normed/Module/Ball/Retraction.lean`](ToMathlib/Analysis/Normed/Module/Ball/Retraction.lean)
      (the retraction onto the unit ball) and
      [`Analysis/InnerProductSpace/Adjoint.lean`](ToMathlib/Analysis/InnerProductSpace/Adjoint.lean)
      (inner products with star projections).
    - [`Analysis/Normed/Group/Basic.lean`](ToMathlib/Analysis/Normed/Group/Basic.lean) and
      [`MeasureTheory/MeasurableSpace/Embedding.lean`](ToMathlib/MeasureTheory/MeasurableSpace/Embedding.lean):
      norm bounds and measurability for the extension by zero `Function.extend Subtype.val g 0`
      of a function on a subset.
    - [`MeasureTheory/Integral/RieszMarkovKakutani/Complex.lean`](ToMathlib/MeasureTheory/Integral/RieszMarkovKakutani/Complex.lean):
      the Riesz–Markov–Kakutani theorem for complex functionals on `C₀(X, ℂ)`, with a finiteness
      criterion for the real Riesz measure in
      [`RieszMarkovKakutani/Real.lean`](ToMathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean).
- [`.github`](.github) contains GitHub-specific configuration files and workflows.
    - [`workflows`](.github/workflows) contains GitHub Actions workflow files.
        - [`ci.yml`](.github/workflows/ci.yml) builds the Lean project on pushes, pull requests
          and manual triggers.
        - [`create-release.yml`](.github/workflows/create-release.yml) creates a new Git tag and
          GitHub release when the `lean-toolchain` file is updated in the `main` branch. Ensure
          the following settings are configured under **Settings > Actions > General > Workflow
          permissions**: "Read and write permissions" and "Allow GitHub Actions to create and
          approve pull requests".
        - [`intentions.yml`](.github/workflows/intentions.yml) runs the `intentions` bot on issue
          comments.
    - [`dependabot.yml`](.github/dependabot.yml) automates CI dependency updates.
- [`.vscode`](.vscode) contains Visual Studio Code configuration files.
    - [`extensions.json`](.vscode/extensions.json) recommends VS Code extensions for the project.
    - [`settings.json`](.vscode/settings.json) defines the project-specific settings for VS Code.
- [`scripts`](scripts) contains scripts to update Mathlib.
- [`.gitignore`](.gitignore) specifies files and folders to be ignored by Git.
- [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) is the code of conduct for the project.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) gives the guidelines for contributing to the project.
- [`lakefile.toml`](lakefile.toml) is the configuration file for the Lake build system; it enables
  Mathlib's standard linter set.
- [`lean-toolchain`](lean-toolchain) specifies the Lean version and toolchain used for the project.
- [`LAYOUT.md`](LAYOUT.md) is this file describing the repo layout.
