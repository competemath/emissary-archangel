import Lake
open Lake DSL System

package frugal

-- frugal_text.cpp: the file's text mapped, never copied (see there)
target frugal_text.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "frugal_text.o"
  let src ← inputTextFile <| pkg.dir / "frugal_text.cpp"
  buildO oFile src #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2", "-std=c++17", "-fno-exceptions", "-fno-rtti"] "c++"

extern_lib frugaltext pkg := do
  let o ← fetch <| pkg.target ``frugal_text.o
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "frugaltext") #[o]

@[default_target]
lean_exe frugal where
  root := `Frugal
  supportInterpreter := true
