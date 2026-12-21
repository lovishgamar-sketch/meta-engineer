import Lake
open Lake DSL
package meta_engineer
@[default_target]
lean_lib MetaEngineer where
  roots := #[`CoreKernel, `Mutator, `EngineLoop, `DSL, `Emitter, `GameKernel, `WorldKernel, `Arena2D, `Protocol, `Reachability, `FixedBounds]
lean_exe meta_engineer where
  root := `Main

lean_exe meta_oracle where
  root := `Oracle
